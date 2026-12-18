#!/usr/bin/env python3
"""
High-precision (50 decimal digits, mpmath) independent verification of all
analytic/transcendental identities and inequalities in:
  Resolution of the Conca-Iyengar-Nguyen-Romer Conjecture on the
  Backelin-Roos Property of Veronese Subrings and Segre Products.
"""
import json
import pathlib
import sys
import mpmath as mp

mp.mp.dps = 50


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    r = 1
    for i in range(1, k + 1):
        r = r * (n - k + i) // i
    return r


def h_veronese(n: int, c: int) -> list[int]:
    h = []
    for i in range(n):
        v = 0
        for j in range(i + 1):
            t = comb_int(n - 1 + j * c, n - 1) * comb_int(n, i - j)
            v += -t if (i - j) % 2 else t
        h.append(v)
    while len(h) > 1 and h[-1] == 0:
        h.pop()
    return h


def h_segre(m: int, n: int) -> list[int]:
    return [comb_int(m - 1, i) * comb_int(n - 1, i) for i in range(m)]


def eval_poly_neg(h: list[int], t: mp.mpf) -> mp.mpf:
    acc = mp.mpf(0)
    for j in range(len(h) - 1, -1, -1):
        acc = acc * (-t) + h[j]
    return acc


def main() -> int:
    # 1. Verify exact Veronese multisection identity to < 1e-40 across (n, c) in [5..20]x[2..20], n(c-1)>=4c
    max_id_err = mp.mpf(0)
    max_rem_ratio = mp.mpf(0)
    min_h_val = mp.mpf("1e100")
    min_h_pair = None
    ver_checked = 0

    for n in range(5, 21):
        for c in range(2, 21):
            if n * (c - 1) < 4 * c:
                continue
            k = (n * (c - 1)) // (4 * c)
            alpha = mp.pi / c
            beta = 2 * mp.pi * k / n
            u = mp.sin(beta) / mp.sin(alpha + beta)
            assert mp.mpf(0) < u <= mp.mpf(1) + mp.mpf("1e-45")
            if u > 1:
                u = mp.mpf(1)
            t = u ** c

            # Direct polynomial evaluation of h_{n,c}(-t)
            h = h_veronese(n, c)
            lhs = eval_poly_neg(h, t)

            # Multisection formula
            s_multi = mp.mpc(0)
            for r in range(c):
                theta = mp.pi * (2 * r + 1) / c
                z = 1 - u * mp.exp(mp.mpc(0, theta))
                s_multi += z ** (-n)
            rhs = ((1 + t) ** n) * s_multi.real / c
            assert abs(s_multi.imag) < mp.mpf("1e-35") * abs(s_multi.real)
            rel_err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
            if rel_err > max_id_err:
                max_id_err = rel_err
            assert rel_err < mp.mpf("1e-38"), f"Multisection mismatch at ({n},{c}): {rel_err}"

            # Check dominant vs remainder and h(-t) > 1 >= (1-t)^C
            d0 = mp.sin(alpha) / mp.sin(alpha + beta)
            dom = 2 * (d0 ** (-n))
            rem = mp.mpf(0)
            for r in range(1, c - 1):
                theta = mp.pi * (2 * r + 1) / c
                dr = abs(1 - u * mp.exp(mp.mpc(0, theta)))
                rem += dr ** (-n)
            ratio = rem / dom
            if ratio > max_rem_ratio:
                max_rem_ratio = ratio
            assert ratio < mp.mpf("0.01"), f"Remainder ratio too big at ({n},{c}): {ratio}"

            C = comb_int(n + c - 1, c) - n
            one_minus_t_C = (1 - t) ** C if t < 1 else mp.mpf(0)
            assert lhs > mp.mpf(1) >= one_minus_t_C, f"Failure at ({n},{c}): lhs={lhs}"
            if lhs < min_h_val:
                min_h_val = lhs
                min_h_pair = (n, c)
            ver_checked += 1

    # 2. Verify all analytic inequalities in Veronese Case 2b at 50 digits
    t1 = mp.mpf(2) ** (mp.mpf(-5) / 2)
    t2 = (1 + 16 / (mp.pi ** 2)) ** (mp.mpf(-5) / 2)
    t3 = (1 + 36 / (mp.pi ** 2)) ** (mp.mpf(-5) / 2)
    tail = (mp.pi ** 5) / (32 * 324)
    analytic_rem_bound = 2 * (t1 + t2 + t3 + tail)
    assert analytic_rem_bound < mp.mpf("0.6354") < 1

    # c = 3 bounds
    sin_7pi12 = mp.sin(7 * mp.pi / 12)
    assert sin_7pi12 > mp.mpf("0.965")
    assert (sin_7pi12 + mp.mpf(1) / 8) / (mp.sqrt(3) / 2) > mp.mpf("1.25")
    assert 1 + 1 / mp.sqrt(6) > mp.mpf("1.25")
    # c = 4 bound
    assert mp.cos(mp.pi / 8) / mp.sin(mp.pi / 4) > mp.sqrt(mp.mpf("1.7"))
    # c >= 5 bounds
    assert mp.cos(mp.pi / 5) > mp.mpf("0.8")
    assert 2 / (5 * mp.pi) > mp.mpf(1) / 8
    assert mp.sqrt(3) / 2 > mp.mpf("0.8")

    # 3. Verify Segre real-evaluation inequality at t = 10 / C across [4..30]x[m..30] \ {(4,4)}
    seg_checked = 0
    min_seg_h = mp.mpf("1e100")
    min_seg_pair = None
    for m in range(4, 31):
        for n in range(m, 31):
            if m == 4 and n == 4:
                continue
            C = (m - 1) * (n - 1)
            t = mp.mpf(10) / C
            h = h_segre(m, n)
            val = eval_poly_neg(h, t)
            rhs = (1 - t) ** C
            assert val > mp.mpf(461) / 2646 > mp.mpf(1) / 11 > rhs, f"Segre fail at ({m},{n})"
            if val < min_seg_h:
                min_seg_h = val
                min_seg_pair = (m, n)
            seg_checked += 1

    # Also verify Bessel limit J_0(2*sqrt(10)) = sum_{j>=0} (-1)^j 10^j/(j!)^2
    j0_val = mp.besselj(0, 2 * mp.sqrt(10))
    assert j0_val > mp.mpf(461) / 2646

    summary = {
        "dps": 50,
        "veronese_checked": ver_checked,
        "max_multisection_rel_err": mp.nstr(max_id_err, 8),
        "max_remainder_ratio": mp.nstr(max_rem_ratio, 10),
        "min_veronese_h_val": mp.nstr(min_h_val, 15),
        "min_veronese_h_pair": list(min_h_pair),
        "analytic_rem_bound_2sum": mp.nstr(analytic_rem_bound, 15),
        "segre_checked": seg_checked,
        "min_segre_h_val": mp.nstr(min_seg_h, 15),
        "min_segre_h_pair": list(min_seg_pair),
        "bessel_J0_2sqrt10": mp.nstr(j0_val, 15),
    }
    out = pathlib.Path(__file__).resolve().parent / "hp_summary.json"
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())