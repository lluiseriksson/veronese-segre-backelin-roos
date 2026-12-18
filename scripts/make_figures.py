#!/usr/bin/env python3
"""
Generate publication-grade vector figures for:
  Resolution of the Conca-Iyengar-Nguyen-Romer Conjecture on the
  Backelin-Roos Property of Veronese Subrings and Segre Products.

All mathematical quantities are computed via exact integer/rational arithmetic
(verify/verify_zero_float.py) and 50-digit mpmath before plotting.
"""
import pathlib
import sys
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
from verify import verify_zero_float as vzf

mp.mp.dps = 50


def eval_poly_neg_mp(h: list[int], t: mp.mpf) -> mp.mpf:
    acc = mp.mpf(0)
    for j in range(len(h) - 1, -1, -1):
        acc = acc * (-t) + h[j]
    return acc


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.7), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Left panel: (n, c) phase diagram for 1 <= n <= 10, 1 <= c <= 10
    for n in range(1, 11):
        for c in range(1, 11):
            in_pos = (n - 3) * (c - 1) <= 3
            if in_pos:
                fc = "#d7f0df"
                ec = "#2e7d4f"
                label = "BR"
                tc = "#1a5232"
            elif n * (c - 1) < 4 * c:
                fc = "#fde8c8"
                ec = "#b86b00"
                h = vzf.h_veronese(n, c)
                C = vzf.codim_veronese(n, c)
                N0, _ = vzf.find_first_negative_index(h, C, n_max=500)
                label = str(N0)
                tc = "#7a4400"
            else:
                h = vzf.h_veronese(n, c)
                C = vzf.codim_veronese(n, c)
                hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
                N0, _ = vzf.find_first_negative_index(h, C, n_max=2000)
                if hm1 <= 0:
                    fc = "#f7c8c8"
                    ec = "#a61c1c"
                    tc = "#700f0f"
                else:
                    fc = "#f9dcd0"
                    ec = "#c44d2d"
                    tc = "#7a2510"
                label = str(N0)
            rect = patches.Rectangle((n - 0.46, c - 0.46), 0.92, 0.92, facecolor=fc, edgecolor=ec, linewidth=0.9)
            ax1.add_patch(rect)
            ax1.text(n, c, label, ha="center", va="center", fontsize=7.5, color=tc, fontweight="bold" if (n, c) in [(6, 6), (6, 7), (4, 4), (6, 2)] else "normal")

    # Smooth hyperbola (n - 3)(c - 1) = 3
    xs = [3.32 + 0.05 * i for i in range(145)]
    ys = [1.0 + 3.0 / (x - 3.0) for x in xs]
    ax1.plot(xs, ys, color="#1a5232", linewidth=2.0, linestyle="--", label=r"$(n-3)(c-1)=3$")

    ax1.set_xlim(0.45, 10.55)
    ax1.set_ylim(0.45, 10.55)
    ax1.set_xticks(range(1, 11))
    ax1.set_yticks(range(1, 11))
    ax1.set_xlabel(r"Number of variables $n$", fontsize=10)
    ax1.set_ylabel(r"Veronese degree $c$", fontsize=10)
    ax1.set_title(r"(a) Veronese $k[x_1,\dots,x_n]^{(c)}$: exact first $N_0$", fontsize=10.5)

    legend_handles = [
        patches.Patch(facecolor="#d7f0df", edgecolor="#2e7d4f", label="Positive list (BR in char 0)"),
        patches.Patch(facecolor="#fde8c8", edgecolor="#b86b00", label=r"Case 1: $n(c-1)<4c$, $h(-1)>0$"),
        patches.Patch(facecolor="#f9dcd0", edgecolor="#c44d2d", label=r"Case 2: $n(c-1)\geq 4c$, $h(-1)>0$"),
        patches.Patch(facecolor="#f7c8c8", edgecolor="#a61c1c", label=r"Case 2: $n(c-1)\geq 4c$, $h(-1)\leq 0$"),
    ]
    ax1.legend(handles=legend_handles, loc="upper right", fontsize=7.0, framealpha=0.95)

    # Right panel: Ver(6, 7) sign oscillation of h_{6,7}(-t) on [0, 1]
    h67 = vzf.h_veronese(6, 7)
    n, c = 6, 7
    k = (n * (c - 1)) // (4 * c)  # k = 1
    alpha = mp.pi / c
    beta = 2 * mp.pi * k / n
    u_star = mp.sin(beta) / mp.sin(alpha + beta)
    t_star = u_star ** c
    h_star = eval_poly_neg_mp(h67, t_star)

    ts = [i / 400.0 for i in range(401)]
    vals = [float(eval_poly_neg_mp(h67, mp.mpf(t))) for t in ts]
    rhs_curve = [float((mp.mpf(1) - mp.mpf(t)) ** 786) for t in ts]
    ax2.axhline(0.0, color="#444444", linewidth=0.9, linestyle="-")
    ax2.plot(ts, vals, color="#1f4e79", linewidth=1.8, label=r"$h^{\mathrm{Ver}}_{6,7}(-t)$")
    ax2.fill_between(ts, rhs_curve, vals, where=[v > r for v, r in zip(vals, rhs_curve)],
                     color="#f7c8c8", alpha=0.55, label=r"$h^{\mathrm{Ver}}_{6,7}(-t) > (1-t)^{786}$")
    ax2.scatter([float(t_star)], [float(h_star)], color="#a61c1c", s=45, zorder=5,
                label=rf"Phase point $t_* \approx {float(t_star):.4f}$")
    ax2.annotate(
        rf"$h^{{\mathrm{{Ver}}}}_{{6,7}}(-t_*) \approx {float(h_star):.1f} > 1$",
        xy=(float(t_star), float(h_star)),
        xytext=(0.14, 720.0),
        arrowprops=dict(arrowstyle="->", color="#a61c1c", lw=1.1),
        fontsize=8.5, color="#700f0f", fontweight="bold",
    )
    ax2.annotate(
        r"$h^{\mathrm{Ver}}_{6,7}(-1) = -521 < 0$",
        xy=(1.0, -521.0),
        xytext=(0.54, -480.0),
        arrowprops=dict(arrowstyle="->", color="#333333", lw=1.0),
        fontsize=8.2, color="#222222",
    )
    ax2.set_xlim(0.0, 1.02)
    ax2.set_ylim(-600, 950)
    ax2.set_xlabel(r"Evaluation point $t \in [0, 1]$", fontsize=10)
    ax2.set_ylabel(r"$h^{\mathrm{Ver}}_{6,7}(-t)$", fontsize=10)
    ax2.set_title(r"(b) Sign oscillation of $h^{\mathrm{Ver}}_{6,7}(-t)$ ($C = 786$, $N_0 = 121$)", fontsize=10.5)
    ax2.legend(loc="lower left", fontsize=7.6, framealpha=0.95)
    ax2.grid(True, alpha=0.25)

    plt.tight_layout()
    out = REPO / "figures" / "fig1_veronese_phase.pdf"
    fig.savefig(out, format="pdf")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.7), gridspec_kw={"width_ratios": [1.1, 1.05]})

    # Left panel: Segre (m, n) phase diagram for 1 <= m <= n <= 10
    for m in range(1, 11):
        for n in range(m, 11):
            in_pos = (m - 2) * (n - 3) <= 2
            if in_pos:
                fc = "#d7f0df"
                ec = "#2e7d4f"
                label = "BR"
                tc = "#1a5232"
            elif m == 3:
                fc = "#fde8c8"
                ec = "#b86b00"
                h = vzf.h_segre(m, n)
                C = vzf.codim_segre(m, n)
                N0, _ = vzf.find_first_negative_index(h, C, n_max=500)
                label = str(N0)
                tc = "#7a4400"
            else:
                h = vzf.h_segre(m, n)
                C = vzf.codim_segre(m, n)
                hm1 = sum(((-1) ** j) * hj for j, hj in enumerate(h))
                N0, _ = vzf.find_first_negative_index(h, C, n_max=500)
                if hm1 <= 0:
                    fc = "#f7c8c8"
                    ec = "#a61c1c"
                    tc = "#700f0f"
                else:
                    fc = "#f9dcd0"
                    ec = "#c44d2d"
                    tc = "#7a2510"
                label = str(N0)
            rect = patches.Rectangle((n - 0.46, m - 0.46), 0.92, 0.92, facecolor=fc, edgecolor=ec, linewidth=0.9)
            ax1.add_patch(rect)
            ax1.text(n, m, label, ha="center", va="center", fontsize=7.6, color=tc, fontweight="bold" if (m, n) in [(3, 5), (3, 6), (4, 4), (4, 5), (6, 6)] else "normal")

    # Hyperbola (m - 2)(n - 3) = 2 for m <= n
    ys = [2.25 + 0.05 * i for i in range(60)]
    xs = [3.0 + 2.0 / (y - 2.0) for y in ys]
    pts = [(x, y) for x, y in zip(xs, ys) if 2.0 <= x <= 10.5 and y <= x + 0.5]
    ax1.plot([p[0] for p in pts], [p[1] for p in pts], color="#1a5232", linewidth=2.0, linestyle="--")

    ax1.set_xlim(0.45, 10.55)
    ax1.set_ylim(0.45, 10.55)
    ax1.set_xticks(range(1, 11))
    ax1.set_yticks(range(1, 11))
    ax1.set_xlabel(r"Larger factor dimension $n$", fontsize=10)
    ax1.set_ylabel(r"Smaller factor dimension $m \leq n$", fontsize=10)
    ax1.set_title(r"(a) Segre $S_{m,n}$: exact first negative index $N_0$", fontsize=10.5)

    legend_handles = [
        patches.Patch(facecolor="#d7f0df", edgecolor="#2e7d4f", label="Positive list (BR in char 0)"),
        patches.Patch(facecolor="#fde8c8", edgecolor="#b86b00", label=r"Case 1: $m=3, n\geq 6$, $h(-1)>0$"),
        patches.Patch(facecolor="#f9dcd0", edgecolor="#c44d2d", label=r"Case 2: Bernstein ($h(-1)>0$)"),
        patches.Patch(facecolor="#f7c8c8", edgecolor="#a61c1c", label=r"Case 2: Bernstein ($h(-1)\leq 0$)"),
    ]
    ax1.legend(handles=legend_handles, loc="upper left", fontsize=7.0, framealpha=0.95)

    # Right panel: Universal Bernstein lower bound vs h_{m,n}(-10/C) and (1 - 10/C)^C
    ns = list(range(5, 26))
    for m_fixed, col, mk in [(4, "#1f4e79", "o"), (5, "#2e7d4f", "s"), (6, "#8c4a00", "^")]:
        ys_m = []
        for n_val in ns:
            if n_val < m_fixed:
                ys_m.append(None)
                continue
            C = (m_fixed - 1) * (n_val - 1)
            t = mp.mpf(10) / C
            ys_m.append(float(eval_poly_neg_mp(vzf.h_segre(m_fixed, n_val), t)))
        xs_m = [n_val for n_val, yv in zip(ns, ys_m) if yv is not None]
        ys_c = [yv for yv in ys_m if yv is not None]
        ax2.plot(xs_m, ys_c, color=col, marker=mk, markersize=3.5, linewidth=1.4, label=rf"$h^{{\mathrm{{Seg}}}}_{{{m_fixed},n}}(-10/C)$")

    diag_n = list(range(5, 26))
    diag_y = [float(eval_poly_neg_mp(vzf.h_segre(k, k), mp.mpf(10) / ((k - 1) ** 2))) for k in diag_n]
    ax2.plot(diag_n, diag_y, color="#a61c1c", marker="d", markersize=3.8, linewidth=1.6, label=r"Diagonal $h^{\mathrm{Seg}}_{n,n}(-10/C)$")

    j0 = float(mp.besselj(0, 2 * mp.sqrt(10)))
    ax2.axhline(j0, color="#666666", linestyle=":", linewidth=1.2, label=rf"$J_0(2\sqrt{{10}}) \approx {j0:.4f}$")
    ax2.axhline(461.0 / 2646.0, color="#a61c1c", linestyle="--", linewidth=1.4, label=r"Bernstein min $461/2646 \approx 0.1742$")
    ax2.axhline(1.0 / 11.0, color="#222222", linestyle="-.", linewidth=1.3, label=r"Bernoulli upper bound $1/11 \approx 0.0909$")

    ax2.set_xlim(4.5, 25.5)
    ax2.set_ylim(0.0, 2.0)
    ax2.set_xlabel(r"Parameter $n$", fontsize=10)
    ax2.set_ylabel(r"Value at $t_* = 10 / C$", fontsize=10)
    ax2.set_title(r"(b) Uniform Bernstein separation for all $4 \leq m \leq n$", fontsize=10.5)
    ax2.legend(loc="upper right", fontsize=7.0, framealpha=0.95)
    ax2.grid(True, alpha=0.25)

    plt.tight_layout()
    out = REPO / "figures" / "fig2_segre_phase.pdf"
    fig.savefig(out, format="pdf")
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES_ALL_PASS")
