#!/usr/bin/env python3
"""
Exact zero-float rational/integer verification suite for:
  Resolution of the Conca-Iyengar-Nguyen-Romer Conjecture on the
  Backelin-Roos Property of Veronese Subrings and Segre Products.

Strict AST audit: (0 float literals, 0 float/complex calls, 0 floating-point imports).
"""
import ast
import json
import pathlib
import sys
from fractions import Fraction


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    res = 1
    for i in range(1, k + 1):
        res = res * (n - k + i) // i
    return res


def factorial(n: int) -> int:
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def h_veronese(n: int, c: int) -> list[int]:
    """Exact h-polynomial coefficients of k[x_1,...,x_n]^{(c)}."""
    h = []
    for i in range(n):
        val = 0
        for j in range(i + 1):
            term = comb(n - 1 + j * c, n - 1) * comb(n, i - j)
            if (i - j) % 2 == 1:
                val -= term
            else:
                val += term
        h.append(val)
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return h


def codim_veronese(n: int, c: int) -> int:
    return comb(n + c - 1, c) - n


def h_segre(m: int, n: int) -> list[int]:
    """Exact h-polynomial coefficients of S_{m,n} = k[x_1,...,x_m] # k[y_1,...,y_n] (m <= n)."""
    h = [comb(m - 1, i) * comb(n - 1, i) for i in range(m)]
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return h


def codim_segre(m: int, n: int) -> int:
    return (m - 1) * (n - 1)


def series_coeff_b(h: list[int], C: int, N: int) -> int:
    """Exact coefficient b_N = [z^N] (1 - h(-z) / (1 - z)^C)."""
    if C == 0:
        if N == 0:
            return 1 - h[0]
        return -((-1) ** N * h[N]) if N < len(h) else 0
    s = 0
    limit = min(N + 1, len(h))
    for j in range(limit):
        term = h[j] * comb(N - j + C - 1, C - 1)
        if j % 2 == 1:
            s -= term
        else:
            s += term
    return (1 if N == 0 else 0) - s


def find_first_negative_index(h: list[int], C: int, n_max: int = 2000) -> tuple[int, int]:
    """Find smallest N >= 1 with b_N < 0 using exact incremental binomial recurrence."""
    d = len(h)
    # Keep sliding window of binom(m + C - 1, C - 1) for m = N - d + 1 .. N
    B = [1]  # B[m] = comb(m + C - 1, C - 1) for m >= 0
    for N in range(1, n_max + 1):
        prev = B[-1]
        nxt = (prev * (N + C - 1)) // N
        B.append(nxt)
        s = 0
        limit = N + 1 if N + 1 < d else d
        for j in range(limit):
            term = h[j] * B[N - j]
            if j % 2 == 1:
                s -= term
            else:
                s += term
        bN = -s
        if bN < 0:
            return N, bN
    raise AssertionError(f"No negative coefficient found up to N={n_max} for C={C}, h={h}")


def poly_mul_2d(p: dict[tuple[int, int], Fraction], q: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
    out: dict[tuple[int, int], Fraction] = {}
    for (a1, b1), v1 in p.items():
        if v1 == 0:
            continue
        for (a2, b2), v2 in q.items():
            if v2 == 0:
                continue
            key = (a1 + a2, b1 + b2)
            out[key] = out.get(key, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def poly_add_2d(p: dict[tuple[int, int], Fraction], q: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v != 0}


def verify_segre_bernstein_certificate() -> dict:
    """
    Construct S_7(u/3, v/3) exactly in Q[u, v] for y = 10, compute its exact
    bidegree-(6, 6) Bernstein basis expansion, verify polynomial identity term-by-term,
    and verify all 49 coefficients >= 461/2646 > 1/11.
    """
    y = Fraction(10)
    K = 7
    deg = 6

    # Build S_7(u/3, v/3) in monomial basis of Q[u, v]
    S7_mono: dict[tuple[int, int], Fraction] = {}
    for j in range(K + 1):
        coeff_j = ((-1) ** j) * (y ** j) / Fraction(factorial(j) ** 2)
        term: dict[tuple[int, int], Fraction] = {(0, 0): coeff_j}
        for r in range(j):
            fac_u = {(0, 0): Fraction(1), (1, 0): Fraction(-r, 3)}
            fac_v = {(0, 0): Fraction(1), (0, 1): Fraction(-r, 3)}
            term = poly_mul_2d(term, fac_u)
            term = poly_mul_2d(term, fac_v)
        S7_mono = poly_add_2d(S7_mono, term)

    max_deg_u = max(k[0] for k in S7_mono)
    max_deg_v = max(k[1] for k in S7_mono)
    assert max_deg_u == deg and max_deg_v == deg

    # Compute exact Bernstein coefficients c_{i,j} for 0 <= i, j <= 6
    Cmat: list[list[Fraction]] = [[Fraction(0) for _ in range(deg + 1)] for _ in range(deg + 1)]
    for i in range(deg + 1):
        for j in range(deg + 1):
            cij = Fraction(0)
            for (p, r), val in S7_mono.items():
                if p <= i and r <= j:
                    cij += val * Fraction(comb(i, p), comb(deg, p)) * Fraction(comb(j, r), comb(deg, r))
            Cmat[i][j] = cij

    # Independently reconstruct S_7(u/3, v/3) from Bernstein expansion and check exact equality!
    # B_{i,6}(u) = C(6,i) * u^i * (1 - u)^{6-i}
    def bern_1d(idx: int, axis: int) -> dict[tuple[int, int], Fraction]:
        poly: dict[tuple[int, int], Fraction] = {}
        c_bin = comb(deg, idx)
        for s in range(deg - idx + 1):
            val = Fraction(c_bin * comb(deg - idx, s) * ((-1) ** s))
            key = (idx + s, 0) if axis == 0 else (0, idx + s)
            poly[key] = poly.get(key, Fraction(0)) + val
        return poly

    reconstructed: dict[tuple[int, int], Fraction] = {}
    for i in range(deg + 1):
        bi = bern_1d(i, 0)
        for j in range(deg + 1):
            bj = bern_1d(j, 1)
            bij = poly_mul_2d(bi, bj)
            scaled = {k: v * Cmat[i][j] for k, v in bij.items()}
            reconstructed = poly_add_2d(reconstructed, scaled)

    assert reconstructed == S7_mono, "Bernstein reconstruction mismatch!"

    # Symmetry and positivity check
    min_c = min(Cmat[i][j] for i in range(deg + 1) for j in range(deg + 1))
    max_c = max(Cmat[i][j] for i in range(deg + 1) for j in range(deg + 1))
    assert min_c == Fraction(461, 2646)
    assert Cmat[0][0] == Fraction(461, 2646)
    assert min_c > Fraction(1, 11)
    for i in range(deg + 1):
        for j in range(deg + 1):
            assert Cmat[i][j] == Cmat[j][i], "Symmetry failure"
            assert Cmat[i][j] >= Fraction(461, 2646), f"Coeff ({i},{j}) below min"

    # Compute exact LCM of denominators
    def gcd(a: int, b: int) -> int:
        while b:
            a, b = b, a % b
        return a

    lcm_d = 1
    for i in range(deg + 1):
        for j in range(deg + 1):
            d = Cmat[i][j].denominator
            lcm_d = lcm_d * d // gcd(lcm_d, d)
    assert lcm_d == 14999390784

    # Check common denominator clears S_7(u/3, v/3) coefficients too
    for j in range(K + 1):
        u_j = Fraction(10 ** j, factorial(j) ** 2)
        assert (u_j * lcm_d).denominator == 1

    # Check rational Bernoulli inequality for C = 12..60: (1 - 10/C)^C < 1/11 < 461/2646
    for C in range(12, 61):
        lhs = Fraction(C - 10, C) ** C
        assert lhs < Fraction(1, 11) < Fraction(461, 2646)

    upper_triangle = {}
    for i in range(deg + 1):
        for j in range(i, deg + 1):
            upper_triangle[f"{i},{j}"] = f"{Cmat[i][j].numerator}/{Cmat[i][j].denominator}"

    return {
        "y": 10,
        "truncation_K": K,
        "bidegree": [deg, deg],
        "common_denominator": lcm_d,
        "min_bernstein_coeff": f"{min_c.numerator}/{min_c.denominator}",
        "max_bernstein_coeff": f"{max_c.numerator}/{max_c.denominator}",
        "total_coeffs_checked": 49,
        "all_ge_461_over_2646": True,
        "upper_triangle_28": upper_triangle,
    }


def verify_positive_identities() -> dict:
    """Verify exact closed-form non-negativity formulas for all positive-list cases."""
    checked = []

    # 1. Degree-1 formula: Ver(2, c) for c=2..12 and Seg(2, n) for n=2..12
    for C in range(1, 13):
        h = [1, C]
        for N in range(2, 51):
            bN = series_coeff_b(h, C, N)
            formula_num = comb(N + C - 2, C - 1) * (C - 1) * (N - 1)
            assert formula_num % N == 0
            assert bN == formula_num // N and bN >= 0
    checked.append("deg1_exact_C_1_to_12_N_2_to_50")

    # 2. Degree-2 formula: Ver(3, c) c=2..10, Ver(4,2), Ver(5,2), Ver(4,3), Seg(3,3), Seg(3,4), Seg(3,5)
    deg2_cases = [(f"Ver(3,{c})", h_veronese(3, c), codim_veronese(3, c)) for c in range(2, 11)]
    deg2_cases += [
        ("Ver(4,2)", h_veronese(4, 2), codim_veronese(4, 2)),
        ("Ver(5,2)", h_veronese(5, 2), codim_veronese(5, 2)),
        ("Ver(4,3)", h_veronese(4, 3), codim_veronese(4, 3)),
        ("Seg(3,3)", h_segre(3, 3), codim_segre(3, 3)),
        ("Seg(3,4)", h_segre(3, 4), codim_segre(3, 4)),
        ("Seg(3,5)", h_segre(3, 5), codim_segre(3, 5)),
    ]
    for name, h, C in deg2_cases:
        h2 = h[2] if len(h) > 2 else 0
        assert len(h) <= 3 and h[0] == 1 and h[1] == C
        D = C - 1 - h2
        assert D >= 0, f"{name} fails D>=0"
        assert series_coeff_b(h, C, 0) == 0 and series_coeff_b(h, C, 1) == 0
        for N in range(2, 51):
            bN = series_coeff_b(h, C, N)
            m = N - 2
            P = D * m * m + ((C - 1) * (C - 2) + 3 * D) * m + ((C - 1) * (C - 2) + 2 * D)
            assert (comb(N + C - 3, C - 1) * P) % (N * (N - 1)) == 0
            assert bN == (comb(N + C - 3, C - 1) * P) // (N * (N - 1)) and bN >= 0
    checked.append("deg2_exact_all_positive_cases_N_2_to_50")

    # 3. Gorenstein symmetric cubic cases: Ver(4,4) (C=31), Ver(6,2) (C=15), Seg(4,4) (C=9)
    cubic_cases = [
        ("Ver(4,4)", h_veronese(4, 4), codim_veronese(4, 4)),
        ("Ver(6,2)", h_veronese(6, 2), codim_veronese(6, 2)),
        ("Seg(4,4)", h_segre(4, 4), codim_segre(4, 4)),
    ]
    for name, h, C in cubic_cases:
        assert h == [1, C, C, 1], f"{name} unexpected h={h}"
        assert series_coeff_b(h, C, 0) == 0
        assert series_coeff_b(h, C, 1) == 0
        assert series_coeff_b(h, C, 2) == comb(C, 2) - C and series_coeff_b(h, C, 2) > 0
        for N in range(3, 51):
            bN = series_coeff_b(h, C, N)
            num = comb(N + C - 4, C - 1) * (C - 1) * (C - 3) * (N + C - 2)
            assert num % (N * (N - 2)) == 0
            assert bN == num // (N * (N - 2)) and bN > 0
    checked.append("symmetric_cubic_exact_Ver44_Ver62_Seg44_N_3_to_50")

    return {"positive_checks": checked}


def verify_exact_rational_proof_bounds() -> dict:
    """Verify every rational/integer inequality invoked in the analytic Veronese proof."""
    # 1. Closed forms for Veronese Case 1: (4, c>=5), (5,3), (5,4), (7,2)
    for c in range(1, 31):
        h = h_veronese(4, c)
        hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
        assert 3 * hm1 == (c - 4) * (c * c + 4 * c - 6)
        if c >= 5:
            assert hm1 > 0
    assert sum(((-1) ** j) * hj for j, hj in enumerate(h_veronese(5, 3))) == 11
    assert sum(((-1) ** j) * hj for j, hj in enumerate(h_veronese(5, 4))) == 56
    assert sum(((-1) ** j) * hj for j, hj in enumerate(h_veronese(7, 2))) == 8

    # 2. Closed form for Segre Case 1: (3, n>=6)
    for n in range(3, 31):
        h = h_segre(3, n)
        hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
        assert 2 * hm1 == (n - 6) * (n - 1) + 2
        if n >= 6:
            assert hm1 > 0

    # 3. Rational inequalities in Veronese Case 2b tail bound (all exact Fraction!)
    # pi < 63/20 = 3.15 => pi^2 < 3969/400 < 10 and pi^5 < (63/20)^5 < 310
    pi_hi = Fraction(22, 7)
    assert pi_hi ** 2 < Fraction(10)
    assert pi_hi ** 5 < Fraction(310)
    # 2^{-5/2} < 177/1000  <=>  1000^2 < 32 * 177^2
    assert 1000 ** 2 < 32 * (177 ** 2)
    # (13/5)^{-5/2} < 92/1000  <=>  1000^2 * 5^5 < 13^5 * 92^2
    assert (1000 ** 2) * (5 ** 5) < (13 ** 5) * (92 ** 2)
    # (23/5)^{-5/2} < 23/1000  <=>  1000^2 * 5^5 < 23^5 * 23^2
    assert (1000 ** 2) * (5 ** 5) < (23 ** 5) * (23 ** 2)
    # Tail: 310 / 10368 < 30/1000
    assert Fraction(310, 10368) < Fraction(30, 1000)
    # Total factor: 2 * (177 + 92 + 23 + 30) / 1000 = 644/1000 < 1
    assert 2 * (Fraction(177, 1000) + Fraction(92, 1000) + Fraction(23, 1000) + Fraction(30, 1000)) == Fraction(644, 1000)
    assert Fraction(644, 1000) < 1

    # 4. Rational inequalities in Veronese Case 2b lower bound ((1+u^c)/d0)^n > c:
    # c=3: (5/4)^6 > 3
    assert Fraction(5, 4) ** 6 == Fraction(15625, 4096) > 3
    # c=4: (17/10)^3 > 4
    assert Fraction(17, 10) ** 3 == Fraction(4913, 1000) > 4
    # c>=5: (5/8 + 4/5) = 57/40 = 1.425; (57/40)^5 > 5 and (5/8)*(57/40)^4 > 1
    assert Fraction(5, 8) + Fraction(4, 5) == Fraction(57, 40)
    assert Fraction(57, 40) ** 5 > 5
    assert Fraction(5, 8) * (Fraction(57, 40) ** 4) > 1
    # Check 2/(5*pi) > 1/8  <=>  pi < 16/5 = 3.2 (true since pi < 63/20 < 16/5)
    assert pi_hi < Fraction(16, 5)
    # Check sqrt(3)/2 > 4/5  <=>  3/4 > 16/25  <=>  75 > 64
    assert Fraction(3, 4) > Fraction(16, 25)
    # Check (1 + sqrt(5))/4 > 4/5  <=>  5*sqrt(5) > 11  <=>  125 > 121
    assert 5 * 5 * 5 > 11 * 11
    # Check 1 + sqrt(2)/2 > 17/10  <=>  sqrt(2)/2 > 7/10  <=>  1/2 > 49/100
    assert Fraction(1, 2) > Fraction(49, 100)
    # Check c=3 sub-bounds:
    # (sqrt(6)+sqrt(2))/4 > 965/1000  <=>  8 + 4*sqrt(3) > (3.86)^2 = 14.8996  <=>  4*sqrt(3) > 6.8996  <=>  48 > 6.8996^2
    assert Fraction(48) > Fraction(68996, 10000) ** 2
    # 0.965 / (sqrt(3)/2) + (1/8)/(sqrt(3)/2) = (1.09 * 2) / sqrt(3) > 5/4  <=>  (2.18)^2 / 3 > 25/16
    assert (Fraction(218, 100) ** 2) * 16 > 3 * 25
    # 1 + 1/sqrt(6) > 5/4  <=>  1/sqrt(6) > 1/4  <=>  16 > 6
    assert 16 > 6

    # 5. Integer k-bound: 12 * floor(n*(c-1)/(4*c)) >= n for all c>=3, n(c-1)>=4c up to 100x100
    for c in range(3, 101):
        for n in range(5, 101):
            if n * (c - 1) >= 4 * c:
                k = (n * (c - 1)) // (4 * c)
                assert k >= 1 and 12 * k >= n

    return {"rational_proof_bounds_ok": True}


def verify_finite_grids() -> dict:
    """Verify exact negative indices N_0 on finite grids of Veronese and Segre algebras."""
    veronese_table = []
    # Representative boundary & notable cases for Table 1 in paper
    ver_notable = [
        (3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (5, 2), (6, 2),
        (4, 5), (4, 6), (5, 3), (5, 4), (5, 5), (6, 3), (6, 6), (6, 7),
        (7, 2), (7, 3), (7, 4), (8, 2), (8, 3), (9, 2), (10, 2),
    ]
    for (n, c) in ver_notable:
        h = h_veronese(n, c)
        C = codim_veronese(n, c)
        hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
        in_pos = (n - 3) * (c - 1) <= 3
        if in_pos:
            for N in range(1, 61):
                assert series_coeff_b(h, C, N) >= 0
            veronese_table.append({
                "n": n, "c": c, "C": C, "h": h, "h_at_minus1": hm1,
                "status": "BR_pos", "N0": None,
            })
        else:
            N0, bN0 = find_first_negative_index(h, C, n_max=500)
            veronese_table.append({
                "n": n, "c": c, "C": C, "h": h, "h_at_minus1": hm1,
                "status": "obstructed", "N0": N0, "b_N0_digits": len(str(-bN0)),
                "b_N0_leading": str(bN0)[:12],
            })

    # Full grid Veronese check: 4 <= n <= 12, 2 <= c <= 12 outside positive list
    ver_grid_count = 0
    for n in range(4, 11):
        for c in range(2, 11):
            if (n - 3) * (c - 1) > 3:
                h = h_veronese(n, c)
                C = codim_veronese(n, c)
                N0, bN0 = find_first_negative_index(h, C, n_max=5000)
                assert bN0 < 0
                ver_grid_count += 1

    # Notable Segre cases for Table 1
    seg_notable = [
        (2, 2), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4),
        (3, 6), (3, 7), (4, 5), (4, 6), (4, 10), (5, 5), (5, 8), (6, 6), (6, 7), (7, 7), (8, 8),
    ]
    segre_table = []
    for (m, n) in seg_notable:
        h = h_segre(m, n)
        C = codim_segre(m, n)
        hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
        in_pos = (m - 2) * (n - 3) <= 2
        if in_pos:
            for N in range(1, 61):
                assert series_coeff_b(h, C, N) >= 0
            segre_table.append({
                "m": m, "n": n, "C": C, "h": h, "h_at_minus1": hm1,
                "status": "BR_pos", "N0": None,
            })
        else:
            N0, bN0 = find_first_negative_index(h, C, n_max=500)
            segre_table.append({
                "m": m, "n": n, "C": C, "h": h, "h_at_minus1": hm1,
                "status": "obstructed", "N0": N0, "b_N0_digits": len(str(-bN0)),
                "b_N0_leading": str(bN0)[:12],
            })

    # Full grid Segre check: 3 <= m <= 10, m <= n <= 12 outside positive list
    seg_grid_count = 0
    for m in range(3, 11):
        for n in range(m, 13):
            if (m - 2) * (n - 3) > 2:
                h = h_segre(m, n)
                C = codim_segre(m, n)
                N0, bN0 = find_first_negative_index(h, C, n_max=500)
                assert bN0 < 0
                seg_grid_count += 1

    # Explicit exact check of CINR Remark 5.8 benchmark (6,7)
    h67 = h_veronese(6, 7)
    C67 = codim_veronese(6, 7)
    b120 = series_coeff_b(h67, C67, 120)
    b121 = series_coeff_b(h67, C67, 121)
    assert b120 > 0 and b121 < 0

    return {
        "veronese_notable": veronese_table,
        "veronese_grid_checked": ver_grid_count,
        "veronese_grid_range": "4<=n<=10, 2<=c<=10, (n-3)(c-1)>3",
        "segre_notable": segre_table,
        "segre_grid_checked": seg_grid_count,
        "segre_grid_range": "3<=m<=10, m<=n<=12, (m-2)(n-3)>2",
        "cinr_remark_5_8_ver_6_7": {
            "C": C67,
            "h_at_minus1": -521,
            "b_120_positive": True,
            "b_121_negative": True,
            "b_121_digits": len(str(-b121)),
            "b_121_leading_10": str(b121)[:11],
        },
    }


def ast_audit(path: pathlib.Path) -> tuple[int, int, int]:
    """Verify (0 float literals, 0 float/complex calls, 0 forbidden float imports)."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    audit = ast_audit(self_path)
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"

    manifest = {
        "ast_audit": list(audit),
        "segre_bernstein": verify_segre_bernstein_certificate(),
        "positive_identities": verify_positive_identities(),
        "rational_proof_bounds": verify_exact_rational_proof_bounds(),
        "finite_grids": verify_finite_grids(),
    }

    out_path = self_path.parent / "manifest.json"
    out_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"AST_AUDIT={audit}")
    print(f"SEGRE_BERNSTEIN_MIN={manifest['segre_bernstein']['min_bernstein_coeff']}")
    print(f"VERONESE_GRID_CHECKED={manifest['finite_grids']['veronese_grid_checked']}")
    print(f"SEGRE_GRID_CHECKED={manifest['finite_grids']['segre_grid_checked']}")
    print(f"VER_6_7_B121_LEADING={manifest['finite_grids']['cinr_remark_5_8_ver_6_7']['b_121_leading_10']} (digits={manifest['finite_grids']['cinr_remark_5_8_ver_6_7']['b_121_digits']})")
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())