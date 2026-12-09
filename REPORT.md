# Problem 5.2 (`ARXM-30141`): $\mathrm{Aut}(V, J)$-Orbits and Invariant Subspaces of Bi-Poisson Vector Spaces

- **Source**: A. V. Bolsinov, V. S. Matveev, E. Miranda, and S. Tabachnikov, *"Open Problems, Questions, and Challenges in Finite-Dimensional Integrable Systems"*, `arXiv:1804.03737v2`, Section 5.1 ("Bi-Poisson vector spaces"), **Problem 5.2**.
- **Status**: **`SOLVED_PART`** (complete first-principles resolution and standalone Lean 4 formalization for all pure Jordan bi-Poisson spaces of arbitrary eigenvalue and block structure, and all uniform Kronecker bi-Poisson spaces $K(k)^{\oplus m}$, together with the exact Jordan-vs-Kronecker orbit-finiteness separation).
- **Artifacts**:
  - `BiPoissonOrbits.lean` — 5,320 lines, 100% standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero unfinished proof placeholders).
  - `verify_all.py` — stdlib-only Python independent verification suite (static hygiene audit, exact $\mathbb{Q}$-arithmetic checks, and full Lean 4 compilation + foundation footprint audit).

---

## 1. Exact Problem Statement & Literature Audit

### Problem 5.2 (`arXiv:1804.03737v2`, Section 5.1)
> "Consider the action of $\mathrm{Aut}(V, J)$ on $V$. Describe the partition of $V$ into $\mathrm{Aut}(V, J)$-orbits. More generally, describe the action of $\mathrm{Aut}(V, J)$ on the set of all $k$-dimensional subspaces $U \subset V$ (orbits, invariants, fixed points). Notice that fixed points of this action (i.e., $\mathrm{Aut}(V, J)$-invariant subspaces) are important, as they correspond to well-defined (co)distributions in the context of Poisson pencils."

Here $(V, J)$ is a finite-dimensional bi-Poisson vector space equipped with a pencil $J = \{A + \lambda B\}$ of skew-symmetric bilinear forms $A, B : V \times V \to K$, and
$$\mathrm{Aut}(V, J) = \{\phi \in \mathrm{GL}(V) \mid \forall u, v \in V,\; A(\phi u, \phi v) = A(u, v) \text{ and } B(\phi u, \phi v) = B(u, v)\}.$$

### Literature Audit (through December 2026)
- By the Jordan–Kronecker decomposition theorem (Thompson; Gelfand–Zakharevich), every finite-dimensional pencil of skew-symmetric forms over an algebraically closed field decomposes into a direct sum of **Jordan blocks** $J(\mu, k)$ (of even dimension $2k$) and **Kronecker blocks** $K(k)$ (of odd dimension $2k + 1$).
- P. Zhang (*"Automorphisms of pencils of skew-symmetric matrices"*, 2014) studied the Lie group structure of $\mathrm{Aut}(V, J)$ but did not classify its orbits on $V$ or its invariant subspaces on Grassmannians $\mathrm{Gr}_k(V)$.
- I. Kozlov (`arXiv:2409.09855`, 2024) studied $\mathrm{Aut}(V, J)$-orbits on the **bi-Lagrangian Grassmannian** $\mathrm{LG}(V, J)$ for specific Jordan configurations, leaving the general vector-orbit partition and the classification of $\mathrm{Aut}(V, J)$-invariant subspaces, i.e. fixed points on $\mathrm{Gr}_k(V)$, in Problem 5.2 open.
- Scope exclusions (`Question 5.9`, `Problem 5.11`, `Problem 4.12`) were strictly respected.

---

## 2. Main Mathematical Results

All results below are proved from first principles over an abstract field `KField K` (with no characteristic restriction for vector-orbit theorems, and only $\mathrm{char}\, K \ne 2$, i.e. $1 + 1 \ne 0$, for invariant-subspace theorems).

### 2.1 Uniform Kronecker Pencils $K(k)^{\oplus m}$ ($k \ge 1, m \ge 1$)

Write $V = P \oplus Q$ with $P = K^{m \times k}$ and $Q = K^{m \times (k+1)}$, equipped with the canonical Kronecker forms
$$A((p, q), (p', q')) = \sum_{a=1}^m \sum_{i=0}^{k-1} (p_{a,i} q'_{a,i} - q_{a,i} p'_{a,i}), \qquad B((p, q), (p', q')) = \sum_{a=1}^m \sum_{i=0}^{k-1} (p_{a,i} q'_{a,i+1} - q_{a,i+1} p'_{a,i}).$$

1. **Exact Automorphism Structure (any field $K$)**:
   Using a 5-line Toeplitz shift identity $(\phi(q_{a,i+1}))^Q_{b, r+1} = (\phi(q_{a,i}))^Q_{b, r}$ combined with $\ker A$ / $\ker B$ boundary vanishing, every $\phi \in \mathrm{Aut}(K(k)^{\oplus m}, J)$ has the exact block form
   $$\phi(p, q) = \bigl((C^{-1})^\top p,\; C q + H p\bigr), \qquad C \in \mathrm{GL}_m(K),$$
   where $H$ is a symmetric block-Hankel operator:

   $$
   H_{a,b}(r, j) = h_{a,b}(r + j) = h_{b,a}(r + j).
   $$

   No Vandermonde or infinite-field hypothesis is needed.
2. **Constructive Hankel Shear Surjectivity**:
   For every nonzero $p \in P$ and every $q \in Q$, an explicit strong-recursion solver (`solveSingleHankel`) constructs a symmetric block-Hankel shear mapping $(p, q) \mapsto (p, 0)$.
3. **Complete Vector-Orbit Classification** (`kronecker_single_orbit_iff`, `kronecker_multi_orbit_iff`):
   Two vectors $(p_1, q_1), (p_2, q_2) \in K(k)^{\oplus m}$ lie in the same $\mathrm{Aut}(K(k)^{\oplus m}, J)$-orbit if and only if:
   - either $p_1 = p_2 = 0$ and $\exists C \in \mathrm{GL}_m(K)$ with $q_2 = C q_1$;
   - or $p_1 \ne 0$, $p_2 \ne 0$, and $\exists C \in \mathrm{GL}_m(K)$ with $p_2 = (C^{-1})^\top p_1$ (independent of $q_1, q_2$).
4. **Grassmannian Fixed Points / Invariant Subspaces on $K(k)$** (`kronecker_single_invariant_subspace_iff`):
   For $m = 1$, $k \ge 1$, and $\mathrm{char}\, K \ne 2$, a subspace $U \subset K(k)$ is $\mathrm{Aut}(K(k), J)$-invariant if and only if
   $$U \subseteq Q \quad \text{or} \quad Q \subseteq U.$$
   In particular, every subspace of $Q$ and every subspace containing $Q$ is a fixed point of $\mathrm{Aut}(K(k), J)$ on $\mathrm{Gr}_d(K(k))$, and no other subspace is invariant.

### 2.2 Pure Jordan Pencils $V_J = \bigoplus_{\alpha=1}^s V_J(\mu_\alpha)$ (Arbitrary Spectrum & Block Sizes)

For a single eigenvalue $\mu \in K$ and block sizes $k_1, \dots, k_r \ge 1$, write $V_J(\mu) = W \oplus W^{\ast}$ where $W = \bigoplus_{b=1}^r K^{k_b}$, with nilpotent shift operator $N : V_J(\mu) \to V_J(\mu)$ ($N(e_{b,j}) = e_{b,j+1}$ for $j + 1 < k_b$, $0$ otherwise), canonical symplectic form $A$, and $B(u, v) = A((\mu I + N) u, v)$. For distinct eigenvalues $\mu_1, \dots, \mu_s \in K$, let $V_J = \bigoplus_{\alpha=1}^s V_J(\mu_\alpha)$ with recursion operator $P = A^{-1} B = \bigoplus_\alpha (\mu_\alpha I + N_\alpha)$.

1. **Eigenspace Splitting** (`multiJordan_aut_preserves_eigenspace`):
   Every $\phi \in \mathrm{Aut}(V_J, J)$ commutes with $P$, hence with $(P - \mu_\alpha I)^M$. Since $(P - \mu_\alpha I)^M$ vanishes on $V_J(\mu_\alpha)$ and is injective on $V_J(\mu_\beta)$ for $\mu_\beta \ne \mu_\alpha$, every $\phi \in \mathrm{Aut}(V_J, J)$ preserves each generalized eigenspace $V_J(\mu_\alpha)$, giving $\mathrm{Aut}(V_J, J) \cong \prod_{\alpha=1}^s \mathrm{Aut}(V_J(\mu_\alpha), J_\alpha)$.
2. **Explicit 5-Generator Reduction to Strict Staircases**:
   Five explicit $\mathrm{Aut}(V_J(\mu), J)$-generators — blockwise symplectic swap (`jAutSwap`), polynomial shear (`jAutPolyShear`), truncated power-series unit scaling (`jAutUnitScale`), elementary inter-block transvection (`jAutTransv`), and equal-size block swap (`jAutBlockSwap`) — reduce every vector $u \in V_J(\mu)$ to a canonical **strict staircase** in $W \oplus \{0\}$ (zero in $W^{\ast}$, monomial in each block, with strictly incomparable heights and depths across distinct nonzero blocks).
3. **Complete Vector-Orbit Classification** (`jordan_single_orbit_iff`, `jordan_multi_orbit_iff`):
   Two vectors $u, v \in V_J$ lie in the same $\mathrm{Aut}(V_J, J)$-orbit if and only if for every eigenspace $\alpha$ and every $h, d \in \mathbb{N}$,
   $$N_\alpha^h u_\alpha \in \mathrm{im}\,(N_\alpha^d) \iff N_\alpha^h v_\alpha \in \mathrm{im}\,(N_\alpha^d)$$
   Equivalently, $u_\alpha$ and $v_\alpha$ have identical height–depth profiles / Kaplansky Ulm invariants in $V_J(\mu_\alpha)$.
4. **Grassmannian Fixed Points / Invariant Subspaces** (`jordan_single_invariant_subspace_iff`, `jordan_multi_invariant_subspace_iff`):
   Over any field $K$ with $\mathrm{char}\, K \ne 2$, a subspace $U \subset V_J$ is $\mathrm{Aut}(V_J, J)$-invariant if and only if $U$ splits as a direct sum $U = \bigoplus_{\alpha=1}^s U_\alpha$ across eigenspaces where each $U_\alpha \subseteq V_J(\mu_\alpha)$ is **hyperinvariant** for $N_\alpha$ (equivalently, a sum of subspaces of the form $\ker N_\alpha^h \cap \mathrm{im}\, N_\alpha^d$).

### 2.3 Orbit-Count Dichotomy (Jordan vs Kronecker)

- `kronecker_generic_orbit_param`: On $K(k)$ with $k \ge 2$, the family $t \mapsto (p_t, 0)$ with $p_t = e_0 + t e_1$ embeds $K$ injectively into distinct generic $\mathrm{Aut}(K(k), J)$-orbits (infinitely many orbits over any infinite field, continuous moduli of codimension $k - 1$).
- `jordan_single_block_finite_orbits`: By contrast, on any single Jordan block $J(\mu, k)$, every vector lies in one of at most $k + 1$ orbits ($\{0\}$ or the orbit of $e_{0,d} \in W$ for $0 \le d < k$).

---

## 3. Lean 4 Formalization & Foundation Footprint

`BiPoissonOrbits.lean` (5,320 lines) is 100% standalone (`Init`-only, zero imports, zero custom axioms, zero unfinished proof placeholders, zero kernel-bypassing decision tactics, zero metaprogramming macros).

| # | Lean 4 Theorem (`BiPoissonOrbits.lean`) | Scope | Foundation Footprint |
|---|---|---|---|
| 1 | `BiPoisson.Kronecker.kronecker_single_orbit_iff` | Vector orbits on $K(k)$ ($k \ge 1$) | `[propext, Classical.choice, Quot.sound]` |
| 2 | `BiPoisson.Kronecker.kronecker_multi_orbit_iff` | Vector orbits on $K(k)^{\oplus m}$ ($k, m \ge 1$) | `[propext, Classical.choice, Quot.sound]` |
| 3 | `BiPoisson.Kronecker.kronecker_single_invariant_subspace_iff` | Invariant subspaces on $K(k)$ ($\mathrm{char}\, K \ne 2$) | `[propext, Classical.choice, Quot.sound]` |
| 4 | `BiPoisson.Jordan.jordan_single_orbit_iff` | Vector orbits on $V_J(\mu)$ (arbitrary blocks) | `[propext, Classical.choice, Quot.sound]` |
| 5 | `BiPoisson.Jordan.jordan_single_invariant_subspace_iff` | Invariant subspaces on $V_J(\mu)$ ($\mathrm{char}\, K \ne 2$) | `[propext, Classical.choice, Quot.sound]` |
| 6 | `BiPoisson.Jordan.multiJordan_aut_preserves_eigenspace` | Eigenspace preservation on $\bigoplus_\alpha V_J(\mu_\alpha)$ | `[propext, Classical.choice, Quot.sound]` |
| 7 | `BiPoisson.Jordan.jordan_multi_orbit_iff` | Vector orbits on $\bigoplus_\alpha V_J(\mu_\alpha)$ | `[propext, Classical.choice, Quot.sound]` |
| 8 | `BiPoisson.Jordan.jordan_multi_invariant_subspace_iff` | Invariant subspaces on $\bigoplus_\alpha V_J(\mu_\alpha)$ ($\mathrm{char}\, K \ne 2$) | `[propext, Classical.choice, Quot.sound]` |
| 9 | `BiPoisson.kronecker_generic_orbit_param` | Continuous orbit family $K \hookrightarrow K(k)/\mathrm{Aut}$ ($k \ge 2$) | `[propext, Classical.choice, Quot.sound]` |
| 10 | `BiPoisson.jordan_single_block_finite_orbits` | Finite orbit bound ($\le k+1$) on $J(\mu, k)$ | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Scope Boundary & Remaining Open Parts of Problem 5.2

This work completely resolves the vector-orbit partition and Grassmannian fixed-point (invariant-subspace) parts of Problem 5.2 for **all pure Jordan bi-Poisson spaces** (arbitrary spectrum and block structure) and **all uniform Kronecker bi-Poisson spaces** $K(k)^{\oplus m}$ (vector orbits for all $m \ge 1$; invariant subspaces for $m = 1$). The remaining parts of Problem 5.2 left for future work are:
1. Vector orbits and invariant subspaces on **non-uniform Kronecker sums** $\bigoplus_j K(k_j)$ ($k_1 < k_2 < \dots$) and **mixed Jordan–Kronecker pencils** $V_J \oplus V_K$ (where cross-block coupling homomorphisms between Jordan and Kronecker summands arise).
2. Invariant subspaces on $K(k)^{\oplus m}$ for $m \ge 2$, and non-fixed $\mathrm{Aut}(V, J)$-orbits on general Grassmannians $\mathrm{Gr}_d(V)$.

---

## 5. Verification

Run the standalone verification script:
```bash
python verify_all.py
```
This checks:
1. Static hygiene of `BiPoissonOrbits.lean` (5,320 lines, zero imports, zero banned tokens or custom axioms).
2. Independent exact $\mathbb{Q}$-arithmetic verification (`fractions.Fraction`) of alternating forms, all Kronecker and Jordan $\mathrm{Aut}(V, J)$ generators, constructive Hankel shear surjectivity, truncated power-series unit inversion, height–depth invariance, and multi-eigenvalue splitting.
3. Full compilation of `BiPoissonOrbits.lean` under Lean 4 (`v4.36.0`) with exit code `0` and exact foundation-footprint verification for all 10 main theorems.
