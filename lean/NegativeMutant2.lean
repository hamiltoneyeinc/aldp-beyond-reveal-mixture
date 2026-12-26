import BeyondRevealMixtureALDP

open BeyondRevealMixtureALDP

example {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hd : 0 ≤ δ) (hd' : δ < 1) :
    ∃ (π : Fin k → ℝ) (m : ℕ) (W : Fin k → Fin m → ℝ), IsPrior π ∧
      IsApproxLDP 10 δ W ∧ ∀ (n : ℕ) (V : Fin k → Fin n → ℝ), IsPureLDP 10 V →
        (1-δ) * mutualInfo π V + δ * priorEntropy π < mutualInfo π W :=
  BeyondRevealMixtureALDP.nonuniform_shannon_reveal_mixture_fails_all_k_ge_3 hk hd hd'
