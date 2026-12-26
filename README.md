# Beyond Reveal-or-Randomize: Contiguous-Power Extremal Geometry, Non-Uniform Frontiers, and the Sharp Shannon Breakdown of Approximate Local Differential Privacy

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25656821.svg)](https://doi.org/10.5281/zenodo.25656821)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

- **Manuscript (6-page vector PDF):** [paper/Hamilton_2026_ALDP_Beyond_Reveal_Mixture.pdf](paper/Hamilton_2026_ALDP_Beyond_Reveal_Mixture.pdf)
- **Zenodo Archive (DOI):** [https://doi.org/10.5281/zenodo.25656821](https://doi.org/10.5281/zenodo.25656821)
- **Author:** Christopher J. Hamilton, O.D. (ORCID: [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))
- **Companion Paper:** *The Reveal-Mixture Law for Posterior Collision Information under Approximate Local Differential Privacy* ([DOI: 10.5281/zenodo.25645466](https://doi.org/10.5281/zenodo.25645466))

![Visual Proof Card](visual_proof_card.png)

## Abstract

We characterize the extremal mechanism geometry of approximate (ε, δ)-local differential privacy (LDP) for every alphabet size k ≥ 2, privacy ratio R = exp(ε) > 1, relaxation δ ∈ [0, 1], and arbitrary prior π ∈ Δ_k, and establish sharp structural bounds and separation theorems for non-uniform Bayes MAP accuracy and Shannon mutual information.

1. **Theorem 1 (Contiguous-Power Extremal Geometry, R > 1):** Generalizing Kairouz–Oh–Viswanath (JMLR 2016) from pure ε-LDP to all approximate (R, δ)-LDP channels, every nonzero channel column decomposes conically into true extreme rays of the pairwise privacy sign-chambers with exact additive pairwise defect max(0, w_i − R·w_j), never decreasing any positively homogeneous convex column utility. A nonzero vector r ≥ 0 is a true extreme ray if and only if its ratio graph G_R(r) on supp(r) is connected — equivalently, either |supp(r)| = 1 (reveal ray) or its nonzero coordinates form contiguous powers {c, cR, ..., cR^ℓ} (ℓ ≥ 1). The exact projective ray count is `2·F(k) − 2^k + k` (where F(k) is the k-th Fubini ordered Bell number: `F(2..5) = 3, 13, 75, 541` giving `4, 21, 138, 1055` rays; the combinatorial encoding count is Lean-verified and linked to rays via the paper bijection and C99 BFS enumeration for k ≤ 5), reducing to `2^k − 2` non-constant pure staircases at δ = 0.
2. **Theorem 2 (Non-Uniform Bayes MAP Extension, R ≥ 1):** For every k ≥ 2, R ≥ 1, δ ∈ [0, 1], and arbitrary sorted prior π₁ ≥ ... ≥ π_k ≥ 0, posterior Bayes MAP guessing accuracy obeys the exact closed-form δ-extension `P_MAP*(π, R, δ) = δ + (1 − δ)·max_m [R·(π₁ + ... + π_m) / (R + m − 1)]`, with explicit primal-dual algebraic closure covering both R > 1 and R = 1.
3. **Theorem 3 (Unconditional Two-Tier Impossibility, all k ≥ 2, R ≥ 1):** Every uniform 2-tier-plus-zeros column (a entries of R, b entries of 1, z zeros) satisfies `H(a·R, b·1) ≥ (1 − z/(k − 1))·H_pure(k, R)` unconditionally (proved per-column in Lean; channel-level averaging corollary in the paper proves ≥ 3 positive tiers are strictly necessary to surpass Reveal-or-Randomize). At R = 1, `I(X; Y) ≤ δ·ln k` holds with equality.
4. **Theorem 4 (Sharp Shannon Mutual-Information Breakdown):** Reveal-or-Randomize fails strictly for Shannon mutual information:
   - **Uniform prior:** for every k ≥ 10 at explicit integer `R = k·(k − 8)` and every δ ∈ (0, 1) (small strictly positive gains of `2.44 × 10⁻⁶` to `1.50 × 10⁻⁴` nats along `R = k·(k − 8)`, peaking at `1.81 × 10⁻⁴` nats at `k = 10, R = 14`; uniform `3 ≤ k ≤ 9` remains open, with all 502 single-orbit types at `k = 9` strictly negative across 4,446 interior cases). Recovers Wang et al. (arXiv:1607.08025, 2016) pure k-subset Shannon capacity via Theorem 1 at δ = 0.
   - **Non-uniform prior:** for every k ≥ 3, there exists a non-uniform prior π ∈ Δ_k at `R = 10` strictly beating every pure-plus-reveal mixture for every δ ∈ (0, 1), via an explicit rational `1/1800` ternary channel on `π = (1/25, 8/25, 16/25)` bounded unconditionally by an exact 6-ray pure-LDP dual (gain `> 2.7817 × 10⁻⁴` nats; lifted to k ≥ 4 by zero-mass padding). Combined with Kairouz–Oh–Viswanath's canonical binary dominance at k = 2 (ICML 2015 / IEEE TIT 2017, formalized as a self-contained prerequisite lemma), this establishes the exact sharp non-uniform threshold `k_nonunif* = 3`.

## Repository Layout & Multi-Tier Independent Verification

| Artifact | Purpose & Verification Scope |
|---|---|
| [paper/Hamilton_2026_ALDP_Beyond_Reveal_Mixture.pdf](paper/Hamilton_2026_ALDP_Beyond_Reveal_Mixture.pdf) | 6-page vector PDF manuscript (+ Typst source [main.typ](paper/main.typ), [refs.bib](paper/refs.bib), and vector figures in [figures/](figures/)) |
| [lean/BeyondRevealMixtureALDP.lean](lean/BeyondRevealMixtureALDP.lean) | Standalone pure-kernel Lean 4.33.1 proof (2,118 lines, 18 public theorems, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) |
| [lean/LockBeyondRevealMixtureALDP.lean](lean/LockBeyondRevealMixtureALDP.lean) | Formal lock module (95 lines: 10 `rfl` definition locks + 10 headline theorem signature locks) + rejected [NegativeMutant1.lean](lean/NegativeMutant1.lean) & [NegativeMutant2.lean](lean/NegativeMutant2.lean) |
| [verification/verify_aldp_v7.c](verification/verify_aldp_v7.c) | Blind standalone GNU C99 (`-std=c99 -O2 -Wall -Wextra -Werror`) independent verifier (BFS ray enumeration k = 2..5, 10,000 MAP channels, 23,085 two-tier cases, 191 staircases k = 10..200, 4,446 k = 9 interior cases, exact 64-bit integer ternary 1/1800 check) |
| [verification/verify_arb80.py](verification/verify_arb80.py) | Standalone 80-digit `flint.arb` rigorous interval verifier |
| [verification/reproducible_aldp_v7_calculator.py](verification/reproducible_aldp_v7_calculator.py) | Zero-dependency Python 3 CLI calculator for ray counts, non-uniform Bayes MAP, uniform k ≥ 10 separation, and the ternary witness |
| [smt/](smt/) | 5 `QF_NRA` SMT-LIB2 algebraic certificates verified `unsat` in both Z3 5.4.1 and cvc5 1.1.2 |
| [MANIFEST.sha256](MANIFEST.sha256) | Strict SHA-256 manifest covering all deliverables (`sha256sum -c --strict MANIFEST.sha256`) |

## Quick Reproducible Verification Commands

```bash
# 1. Verify file integrity
sha256sum -c --strict MANIFEST.sha256

# 2. Run zero-dependency Python calculator
python3 verification/reproducible_aldp_v7_calculator.py --k 12

# 3. Compile and run blind standalone GNU C99 verifier
gcc -std=c99 -O2 -Wall -Wextra -Werror verification/verify_aldp_v7.c -o /tmp/verify_aldp_v7 -lm
/tmp/verify_aldp_v7

# 4. Run 80-digit flint.arb interval verifier (requires python-flint)
python3 verification/verify_arb80.py

# 5. Replay dual SMT proofs (requires z3 and cvc5)
z3 smt/s1_map_dual_feasibility_k3.smt2 && cvc5 smt/s1_map_dual_feasibility_k3.smt2
z3 smt/s2_map_pointwise_hinge.smt2 && cvc5 smt/s2_map_pointwise_hinge.smt2
z3 smt/s3_map_r1_boundary.smt2 && cvc5 smt/s3_map_r1_boundary.smt2
z3 smt/s4_two_tier_concavity_2nd_deriv.smt2 && cvc5 smt/s4_two_tier_concavity_2nd_deriv.smt2
z3 smt/s5_uniform_sg_k12_poly.smt2 && cvc5 smt/s5_uniform_sg_k12_poly.smt2
```

(In a Mathlib v4.33.1 environment, check the Lean files with `lean -DwarningAsError=true lean/BeyondRevealMixtureALDP.lean`, `lean -DwarningAsError=true lean/LockBeyondRevealMixtureALDP.lean`, and `leanchecker -v BeyondRevealMixtureALDP`.)

## Citation

```bibtex
@misc{hamilton2026beyondreveal,
  author       = {Hamilton, Christopher J.},
  title        = {Beyond Reveal-or-Randomize: Contiguous-Power Extremal Geometry, Non-Uniform Frontiers, and the Sharp Shannon Breakdown of Approximate Local Differential Privacy},
  year         = {2026},
  month        = {dec},
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25656821},
  url          = {https://doi.org/10.5281/zenodo.25656821}
}
```
