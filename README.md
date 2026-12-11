# $\mathrm{Aut}(V, J)$-Orbits and Invariant Subspaces of Bi-Poisson Vector Spaces (`arXiv:1804.03737v2`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR](https://img.shields.io/badge/unsolved--science-PR_%234797-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4797)
[![Verify Lean 4](https://github.com/sntntHb/bipoisson-orbits-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/bipoisson-orbits-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076118.svg)](https://doi.org/10.5281/zenodo.25076118)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles classification of vector orbits and Grassmannian fixed points ($\mathrm{Aut}(V, J)$-invariant subspaces) for **Problem 5.2** of Bolsinov, Matveev, Miranda, and Tabachnikov, *Open Problems, Questions, and Challenges in Finite-Dimensional Integrable Systems* (`arXiv:1804.03737v2`, `ARXM-30141`).

## Main Results

All theorems are proved from first principles over an abstract field `KField K`:

1. **Uniform Kronecker Pencils $K(k)^{\oplus m}$ (`kronecker_single_orbit_iff`, `kronecker_multi_orbit_iff`, `kronecker_single_invariant_subspace_iff`):**
   - Exact Toeplitz/Hankel automorphism structure $\phi(p, q) = ((C^{-1})^\top p, C q + H p)$ and constructive Hankel shear surjectivity over any field $K$.
   - Complete vector-orbit classification for all $k, m \ge 1$.
   - Complete invariant-subspace classification on $K(k)$ ($\mathrm{char}\, K \ne 2$): $U$ is $\mathrm{Aut}(K(k), J)$-invariant iff $U \subseteq Q$ or $Q \subseteq U$.
2. **Pure Jordan Pencils $V_J = \bigoplus_{\alpha=1}^s V_J(\mu_\alpha)$ (`multiJordan_aut_preserves_eigenspace`, `jordan_single_orbit_iff`, `jordan_multi_orbit_iff`, `jordan_single_invariant_subspace_iff`, `jordan_multi_invariant_subspace_iff`):**
   - Generalized eigenspace splitting $\mathrm{Aut}(V_J, J) \cong \prod_\alpha \mathrm{Aut}(V_J(\mu_\alpha), J_\alpha)$ and explicit 5-generator reduction to canonical strict staircases.
   - Complete vector-orbit classification by height–depth invariants $N_\alpha^h u_\alpha \in \mathrm{im}\, N_\alpha^d$ (any field $K$).
   - Complete invariant-subspace classification ($\mathrm{char}\, K \ne 2$): $U$ splits across eigenspaces into hyperinvariant subspaces of $N_\alpha$.
3. **Jordan vs. Kronecker Orbit-Count Dichotomy (`kronecker_generic_orbit_param`, `jordan_single_block_finite_orbits`):**
   - $K$ embeds injectively into generic $\mathrm{Aut}(K(k), J)$-orbits for $k \ge 2$, whereas every vector on $J(\mu, k)$ lies in one of at most $k + 1$ orbits.

*Scope note:* Completely disjoint from open PRs `#2634` (Question 5.9), `#4150` (Problem 5.11), and `#4778` (Problem 4.12). Remaining open cases of Problem 5.2 (non-uniform Kronecker sums, mixed Jordan–Kronecker pencils, $m \ge 2$ invariant subspaces on $K(k)^{\oplus m}$, and non-fixed orbits on general Grassmannians) are documented explicitly in [`REPORT.md`](REPORT.md).

## Files

- [`BiPoissonOrbits.lean`](BiPoissonOrbits.lean) — 5,320-line standalone pure Lean 4 (`Init`-only) formalization (10 main exported theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (static audit, exact $\mathbb{Q}$-arithmetic generator/Hankel/height–depth checks, and full Lean 4 compilation + axiom audit).
- [`REPORT.md`](REPORT.md) — complete proof and verification summary.

## Verification

```bash
lean BiPoissonOrbits.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
