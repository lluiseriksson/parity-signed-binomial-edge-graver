#!/usr/bin/env python3
"""
Generate 300-DPI publication figures using exact integer / mpmath evaluations.
"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import mpmath as mp

mp.mp.dps = 50

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def make_fig1(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Panel (a): paw4 (L_{3,1}) with sharp universal {1, 2, 3} weights for (x_4^2 - y_4^2) x_1 y_2 x_3
    ax1.set_title(r"(a) Sharp Universal $\{1, 2, 3\}$-Weight Order on $L_{3,1}$", pad=10)
    pos = {1: (0.2, 1.35), 2: (1.55, 0.75), 3: (0.2, 0.15), 4: (2.85, 0.75)}
    edges = [(1, 2), (2, 3), (3, 1), (2, 4)]
    for u, v in edges:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        ax1.plot([x1, x2], [y1, y2], color="#334155", lw=2.2, zorder=1)
        mx, my = (x1 + x2) / 2, (y1 + y2) / 2
        if (u, v) == (3, 1):
            ax1.text(mx - 0.15, my, r"$-$", fontsize=12, ha="center", va="center", color="#b91c1c", fontweight="bold")
        else:
            ax1.text(mx, my + 0.12, r"$-$", fontsize=12, ha="center", va="center", color="#b91c1c", fontweight="bold")

    labels = {
        1: ("1", "int", r"$w(x_1)=1,\; w(y_1)=3$", (0.08, 0.30)),
        2: ("2", "int", r"$w(y_2)=1,\; w(x_2)=3$", (0.10, 0.32)),
        3: ("3", "int", r"$w(x_3)=1,\; w(y_3)=3$", (0.08, -0.32)),
        4: ("4", "end", r"$w(x_4)=2,\; w(y_4)=1$", (-0.05, -0.32)),
    }
    for v, (txt, role, wtxt, (dx, dy)) in labels.items():
        x, y = pos[v]
        fc = "#dbeafe" if role == "int" else "#fef3c7"
        ec = "#1d4ed8" if role == "int" else "#b45309"
        circ = patches.Circle((x, y), 0.17, facecolor=fc, edgecolor=ec, lw=2.0, zorder=3)
        ax1.add_patch(circ)
        ax1.text(x, y, txt, ha="center", va="center", fontsize=11, fontweight="bold", color="#0f172a", zorder=4)
        ax1.text(x + dx, y + dy, wtxt, ha="center", va="center", fontsize=8.8, color="#0f172a")

    ax1.text(
        1.52, -0.58,
        r"Target: $f = (x_4^2 - y_4^2)\,x_1 y_2 x_3 \in \mathcal{G}_{\succ_w}(\mathcal{I}_{L_{3,1}})$"
        "\n"
        r"$w(u) = 7 > 5 = w(v)$;   $r \geq 1,\, s \leq 2,\, r+s$ even $\Rightarrow 2r - s \geq +1$",
        ha="center", va="center", fontsize=8.6,
        bbox=dict(boxstyle="round,pad=0.38", facecolor="#f8fafc", edgecolor="#94a3b8"),
    )
    ax1.set_aspect("equal")
    ax1.set_xlim(-0.55, 3.60)
    ax1.set_ylim(-0.92, 1.82)
    ax1.axis("off")

    # Panel (b): Sharp parity-admissible dominance margin min_{(r,s): r>=1, 0<=s<=2, r+s even} ((h-1)r - s)
    ax2.set_title(r"(b) Parity-Admissible Minimum Margin vs. $h = w(\bar{t}_k)$", pad=10)
    h_vals = [1, 2, 3, 4, 5, 6]
    margins = [min((h - 1) * r - s for r in (1, 2) for s in (0, 1, 2) if (r + s) % 2 == 0) for h in h_vals]
    colors = ["#dc2626" if m < 0 else ("#d97706" if m == 0 else "#15803d") for m in margins]
    bars = ax2.bar(h_vals, margins, color=colors, width=0.58, edgecolor="#1e293b", lw=1.0, zorder=3)
    ax2.axhline(0, color="#0f172a", lw=1.2, zorder=2)
    ax2.axvline(2.5, color="#15803d", lw=1.3, ls="--", zorder=2)
    ax2.text(2.65, 3.85, "Strict dominance\n" + r"($h = w(\bar{t}_k) \geq 3$)", color="#15803d", fontsize=8.8, fontweight="bold", ha="left", va="center")
    ax2.text(0.85, 2.35, "Reduction / tie\n" + r"zone ($h \leq 2$)", color="#b91c1c", fontsize=8.6, ha="left", va="center")
    for bar, m in zip(bars, margins):
        lbl = "0" if m == 0 else f"{m:+d}"
        y_pos = m + 0.14 if m >= 0 else m - 0.16
        ax2.text(bar.get_x() + bar.get_width() / 2, y_pos, lbl, ha="center", va="bottom" if m >= 0 else "top", fontsize=9, fontweight="bold")
    ax2.set_xticks(h_vals)
    ax2.set_xlabel(r"Opposite interior-variable weight $h = w(\bar{t}_k)$")
    ax2.set_ylabel(r"Parity-admissible min margin $\min_{r+s\;\mathrm{even}}((h-1)r - s)$")
    ax2.set_ylim(-2.8, 4.9)
    ax2.grid(axis="y", ls=":", alpha=0.5, zorder=0)

    plt.tight_layout()
    plt.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Exact integer formulas evaluated via mpmath for plotting
    ns_all = list(range(3, 13))
    y_kn = [float(mp.log10(n * (n - 1) * (6 * n - 11))) for n in ns_all]
    y_pn = [float(mp.log10(2 * (2 ** n - n - 1))) for n in ns_all]
    y_l3 = [
        float(mp.log10(((n - 3) + 5) * (2 ** n) + (2 * 3 - 5) * (2 ** 3) - 4 * (2 ** (n - 3)) - 2 * n + 4))
        for n in ns_all
    ]
    ns_odd = [n for n in ns_all if n % 2 == 1]
    y_codd = [float(mp.log10(2 * n * (2 ** n - 1))) for n in ns_odd]
    ns_even = [n for n in ns_all if n % 2 == 0]
    y_ceven = [float(mp.log10(2 * n * (2 ** (n - 2) - 1))) for n in ns_even]

    ax1.set_title(r"(a) Exact Graver Cardinality $\log_{10}|\mathrm{Gr}(\mathcal{I}_G)|$ ($\mathrm{char}\,F \neq 2$)", pad=10)
    ax1.plot(ns_odd, y_codd, "o-", color="#b91c1c", lw=2.0, ms=6, label=r"Odd cycles $C_{2m+1}$: $2n(2^n-1)$")
    ax1.plot(ns_all, y_l3, "s--", color="#7c3aed", lw=1.8, ms=5, label=r"Odd tadpoles $L_{3,n-3}$ (deg $n+1$)")
    ax1.plot(ns_even, y_ceven, "D-", color="#1d4ed8", lw=2.0, ms=5.5, label=r"Even cycles $C_{2m}$: $2n(2^{n-2}-1)$")
    ax1.plot(ns_all, y_pn, "^-", color="#0f766e", lw=1.8, ms=5.5, label=r"Paths $P_n$: $2(2^n - n - 1)$")
    ax1.plot(ns_all, y_kn, "v:", color="#475569", lw=1.8, ms=5.5, label=r"Complete $K_n$: $n(n-1)(6n-11)$")
    ax1.set_xlabel("Number of vertices $n$")
    ax1.set_ylabel(r"$\log_{10} |\mathrm{Gr}(\mathcal{I}_G)|$")
    ax1.set_xticks(ns_all)
    ax1.grid(True, ls=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.92)

    # Panel (b): Same-order unbalanced/balanced signed cycle ratio and complete-graph parity amplification
    ax2.set_title(r"(b) Amplification: $K_n$ Ratio and Signed $C_n$ Unbal./Bal. Ratio", pad=10)
    ns_k = list(range(2, 13))
    kn_ratio = [6 * n - 11 for n in ns_k]
    ax2.plot(ns_k, kn_ratio, "o-", color="#1d4ed8", lw=2.0, ms=5.5, label=r"$|\mathrm{Gr}(\mathcal{I}_{K_n})| / |\mathrm{Gr}(\mathcal{J}_{K_n})| = 6n - 11$")
    ax2.set_xlabel("Number of vertices $n$")
    ax2.set_ylabel(r"Complete-graph ratio $6n - 11$", color="#1d4ed8")
    ax2.tick_params(axis="y", labelcolor="#1d4ed8")
    ax2.set_xticks(ns_k)
    ax2.grid(True, ls=":", alpha=0.5)

    ax2b = ax2.twinx()
    ns_cyc = list(range(3, 13))
    cyc_fac = [float(mp.mpf(2 ** n - 1) / mp.mpf(2 ** (n - 2) - 1)) for n in ns_cyc]
    ax2b.plot(ns_cyc, cyc_fac, "s--", color="#b91c1c", lw=1.8, ms=5, label=r"Signed $C_n$ unbal./bal.: $(2^n-1)/(2^{n-2}-1) \to 4$")
    ax2b.axhline(4.0, color="#b91c1c", lw=1.1, ls=":", alpha=0.7)
    ax2b.set_ylabel(r"Signed $C_n$ unbalanced/balanced ratio", color="#b91c1c")
    ax2b.tick_params(axis="y", labelcolor="#b91c1c")
    ax2b.set_ylim(3.5, 7.6)

    lines1, labels1 = ax2.get_legend_handles_labels()
    lines2, labels2 = ax2b.get_legend_handles_labels()
    ax2.legend(lines1 + lines2, labels1 + labels2, loc="upper left", frameon=True, facecolor="white", framealpha=0.92)

    plt.tight_layout()
    plt.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    make_fig1(os.path.join(base, "fig1_switching_and_weights.png"))
    make_fig2(os.path.join(base, "fig2_graver_scaling.png"))
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
