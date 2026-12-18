# Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals

**Author:** Lluis Eriksson
**License:** MIT

Companion verification and formalization repository for:
> *Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals: Resolution of the Badiane-Burke-Skoldberg Conjecture*

## Main Results

1. **Exact Characteristic-Free Fiber Theorem (Theorem 2 & Corollary 3):** Complete characterization of $u - v \in \mathcal{I}_{G,\sigma}$ for every finite simple signed graph $(G,\sigma)$ over every field $F$ (including $\operatorname{char} F = 2$) and over $\mathbb{Z}$, yielding the exact $\mathbb{N}^n$-graded Hilbert function of $S/\mathcal{I}_{G,\sigma}$.
2. **Resolution of Badiane-Burke-Skoldberg Conjecture 3.3 (Theorem 7):** Unconditional proof that $\mathcal{S}(\mathcal{I}_{G,\sigma}) = \mathcal{U}(\mathcal{I}_{G,\sigma}) = \mathrm{Gr}(\mathcal{I}_{G,\sigma})$ for every finite simple signed graph $(G,\sigma)$ and every field $F$ (and over $\mathbb{Z}$), via a negative-cycle sign-transport contradiction and an explicit universal $\{1,2,3\}$-weight monomial order whose interior weight $3$ is sharp.
3. **Sharp Degree Bound and Extremal Classification (Theorem 9):** $\max\deg(\mathrm{Gr}(\mathcal{I}_{G,\sigma})) \le n + 1$ for all $n$-vertex signed graphs (with $\max\deg(\emptyset) = 0$); for parity binomial edge ideals ($\sigma \equiv -1$, $n \ge 3$), equality holds if and only if $G$ is an odd tadpole graph $L_{2k+1,\ell}$ (exactly $\lfloor (n-1)/2 \rfloor$ extremal graphs per $n$), contrasted with a chorded signed $K_4 - e$ attaining degree $5 = n + 1$.
4. **Exact Closed-Form Cardinalities and Unicyclic $n^2$ Law (Theorem 10):** Exact formulas for $|\mathrm{Gr}(\mathcal{I}_G)|$ ($\operatorname{char} F \neq 2$; divide by $2$ in $\operatorname{char} F = 2$, while minimal-path signature counts are characteristic-independent) on $K_n$, trees, $P_n$, $K_{p,q}$, $C_{2m}$, $C_{2m+1}$, and $L_{c,\ell}$, the $n^2$ minimal-path signature law for all connected unicyclic non-bipartite graphs, and exact signed/parity cycle scaling ratios ($4$ for same-order unbalanced/balanced signed $C_n$; $8$ for adjacent parity cycles $C_{2m+1}/C_{2m}$).

## Verification Layers

| Layer | Artifact | Scope |
|---|---|---|
| Zero-Float Exact Algebra | `verify/verify_zero_float.py` | AST `(0,0,0)`; 17 fiber checks; 10 signed/parity graphs full `{1,2,3}`-weight reduced GB over `QQ` (1,358 checks) and `GF(2)` (679 checks); 4 exact Graver censuses within box $\sum d_i \le n+1, d_i \le 2$; all 141 non-isomorphic connected graphs on $n = 3,4,5,6$; all Theorem 10 canonical families (including $K_{4,4}$) and same-order signed cycles $C_3$ to $C_6$ |
| High-Precision Checks | `verify/hp_check.py` | 60-digit `mpmath` checks on finite instances of ratios and identities (`HP_ALL_PASS`) |
| Unit & Adversarial Tests | `tests/test_verification.py` | 7 `pytest -W error` tests including 4 adversarial negative controls |
| TeX Parity Audit | `verify/check_tex_parity.py` | Exact digit-for-digit check of all 17 Table 1 rows (68 numeric cells) in `paper/main.tex` against `verify/results.json` plus prose hygiene and Appendix A counts |
| Pure-`Init` Lean 4.36.0 | `lean/ParityBinomialEdgeGraver.lean` | 34 audited supporting lemmas and arithmetic certificates (19 general all-$n$/all-$r$/all-$(c,\ell)$ structural & algebraic lemmas + 15 exact reference evaluations), `-DwarningAsError=true`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, `leanchecker` verified |

## Reproduce Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/
python verify/check_tex_parity.py
sha256sum --check SHA256SUMS
cd lean
lake build
lake env lean AuditAxioms.lean
lake env leanchecker ParityBinomialEdgeGraver
```
