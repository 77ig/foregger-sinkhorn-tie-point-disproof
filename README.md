# Disproof of the Foregger–Sinkhorn Tie-Point Conjecture in Dimension Eight

Self-contained Lean 4 (`v4.35.0`, pure `Init`, zero Mathlib dependencies) formalization of Theorem 1 of Yair Lavi (`arXiv:2608.13025`, August 2026), disproving the Foregger–Sinkhorn tie-point conjecture (Minc Conjecture 41, 1986/1987).

## Theorem

In [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean), we prove `ForeggerSinkhornTiePoint.foregger_sinkhorn_tie_point_disproof`:

Over every Dedekind-complete linearly ordered field `R` (the categorical axiomatization of `ℝ`), there exist an $8 \times 8$ nearly decomposable support $D_8$ with zero set $Z_8 = [8]^2 \setminus D_8$, a doubly stochastic matrix $A_\beta$ with exact support $D_8$ (where $\beta \in (59/100, 3/5)$ is the unique real root of $7x^3 - 13x^2 + 12x - 4 = 0$), and a prescribed zero $g = (0, 4) \in Z_8$ (1-indexed $(1, 5)$) such that:

1. $D_8$ is nearly decomposable (verified directly from the zero-submatrix definition over all $2^8$ row subsets and 19 explicit deletion witnesses).
2. $A_\beta$ is doubly stochastic with exact support $D_8$ and is the **unique global minimizer** of the permanent on the entire closed face $\Omega_8(Z_8)$.
3. $\operatorname{per} A_\beta(0 \mid 4) > \operatorname{per} A_\beta$.
4. $g = (0, 4)$ is **not** a tie point for $D_8$: $(D_8 \cup \{(0, 4)\}) \setminus \{(3, 4)\}$ remains fully indecomposable.

## Proof Method

- Exact univariate (`Poly1`) and bivariate (`Poly2`) integer polynomial reflection over any `RealField R`.
- Existence and uniqueness of $\beta \in (59/100, 3/5)$ from Dedekind completeness via the exact integer monotonicity identity $84(g(x) - g(y)) = (x - y)(147(x - y)^2 + (21(x + y) - 26)^2 + 332)$.
- Sparse pruned Laplace expansion (`permPruned`) reducing $\operatorname{per}(M)$ on $\Omega_8(Z_8)$ to the 6 matching products and $\operatorname{per} A_\beta(0 \mid 4)$ to its unique matching product.
- Multiaffine convex combination of the 8 corners $C_{ijk}(t)$, exact integer SOS/Bernstein positivity certificates for all 7 non-$(1,1,1)$ corners ($> 1/50 > C_{111}(\beta)$), and an exact 18-term positive 2D Bernstein certificate for $219520000(q_8(t) - q_8(\beta)) = (t - \beta)^2 R(t, \beta) \pmod{g(\beta)}$.
