# Resolution of the Conca-Iyengar-Nguyen-Romer Conjecture on the Backelin-Roos Property of Veronese Subrings and its Segre Counterpart

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT

Companion verification repository for:

> **Lluis Eriksson**, *Resolution of the Conca-Iyengar-Nguyen-Romer Conjecture on the Backelin-Roos Property of Veronese Subrings and its Segre Counterpart* (December 2026).

## Main Results

1. **Veronese subrings (Theorem 1.1):** For all integers $n, c \ge 1$, the formal power series $F^{\mathrm{Ver}}_{n,c}(z) = 1 - h^{\mathrm{Ver}}_{n,c}(-z)/(1-z)^{C^{\mathrm{Ver}}_{n,c}} \in \mathbb{Z}[[z]]$ has all non-negative coefficients if and only if $(n - 3)(c - 1) \le 3$.
2. **Segre products (Theorem 1.2):** For all integers $1 \le m \le n$, the formal power series $F^{\mathrm{Seg}}_{m,n}(z) = 1 - h^{\mathrm{Seg}}_{m,n}(-z)/(1-z)^{(m-1)(n-1)} \in \mathbb{Z}[[z]]$ has all non-negative coefficients if and only if $(m - 2)(n - 3) \le 2$.
3. **Backelin-Roos classification (Corollary 1.3):** Combining Theorems 1.1 and 1.2 with Backelin-Froberg (1985) and Conca-Iyengar-Nguyen-Romer (*Acta Math. Vietnam.* 40, 2015, 353-374):
   - Over **any field** of arbitrary characteristic, no Veronese subring with $(n-3)(c-1) > 3$ and no Segre product with $(m-2)(n-3) > 2$ has the Backelin-Roos property.
   - Over an **algebraically closed field of characteristic 0**, these two hyperbolas give exact necessary and sufficient characterizations (and for $c = 2$, $n \le 6$ is exact over every field).

## Verification Layers

| Layer | File | Exact Scope |
|---|---|---|
| Exact Zero-Float | `verify/verify_zero_float.py` | Pure `int`/`Fraction` AST `(0, 0, 0)`: bidegree-(6,6) Bernstein identity for $S_7(u/3,v/3)$ (all 49 coefficients $\ge 461/2646$), positive-side closed forms on selected ranges ($C \le 12$, $c \le 10$, $N \le 50$), rational proof bounds, and exact integer $N_0$ on 58 obstructed Veronese pairs ($4 \le n \le 10, 2 \le c \le 10$) and 48 obstructed Segre pairs ($3 \le m \le 10, m \le n \le 12$). |
| 50-Digit High-Precision | `verify/hp_check.py` | `mpmath` (50 dps): multisection identity (max rel. err. $< 10^{-48}$ on 299 Veronese pairs), numerical remainder bound ($< 0.6354$), $h^{\mathrm{Ver}}_{n,c}(-t_*) \ge 3.8819 > 1$, and Segre $h^{\mathrm{Seg}}_{m,n}(-10/C) > 461/2646 > 1/11 > (1-10/C)^C$ on 377 pairs. |
| Automated Tests | `tests/test_all.py` | `pytest -v -W error`: 9 tests (importing `verify_zero_float`) covering boundary sharpness, $h(-1) \le 0$ oscillation cases, manifest/HP consistency, and 3 adversarial negative controls. |
| TeX Parity Audit | `verify/check_tex_parity.py` | Parses all 16 rows (32 pairs) of Table 1 and all 28 entries of Appendix Table 3 against `verify/manifest.json` and `verify/hp_summary.json`, plus hygiene checks. |
| Lean 4.36.0 (`Init`-only) | `lean/BackelinRoos.lean` | 19 theorems (18 universally quantified + 1 closed rational-inequality bundle; `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, all axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, zero `Classical.choice`, `leanchecker --fresh` exit 0). General Hilbert-series derivations, Proposition 2.1, specialization of `altSum_ge_odd_trunc` to $T_j$, and real-analytic steps of Section 3 are proved mathematically in `paper/main.tex`; selected numerical consequences are checked at 50-digit working precision in `verify/hp_check.py`. |

## Reproduction

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
PYTHONPATH=. pytest -v -W error tests/test_all.py
python3 verify/check_tex_parity.py
(cd lean && lean -DwarningAsError=true -o BackelinRoos.olean BackelinRoos.lean \
  && LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean \
  && LEAN_PATH=. leanchecker --fresh BackelinRoos)
sha256sum --check SHA256SUMS
```
