import BeyondRevealMixtureALDP

namespace LockBeyondRevealMixtureALDP
open BeyondRevealMixtureALDP Finset
variable {k m : ℕ} (π : Fin k → ℝ) (W : Fin k → Fin m → ℝ) (R δ : ℝ)

theorem lock_def_IsPrior : IsPrior π = ((∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1) := rfl
theorem lock_def_IsChannel :
    IsChannel W = ((∀ i y, 0 ≤ W i y) ∧ ∀ i, ∑ y, W i y = 1) := rfl
theorem lock_def_pairDefect (i j : Fin k) :
    pairDefect R W i j = ∑ y, max 0 (W i y - R * W j y) := rfl
theorem lock_def_IsApproxLDP :
    IsApproxLDP R δ W = (IsChannel W ∧ ∀ i j, i ≠ j → pairDefect R W i j ≤ δ) := rfl
theorem lock_def_IsPureLDP : IsPureLDP R W = IsApproxLDP R 0 W := rfl
theorem lock_def_condEntropy :
    condEntropy π W = ∑ y, ((∑ i, Real.negMulLog (π i * W i y)) -
      Real.negMulLog (∑ i, π i * W i y)) := rfl
theorem lock_def_mutualInfo : mutualInfo π W = priorEntropy π - condEntropy π W := rfl
theorem lock_def_bayesMAP (hk : 0 < k) :
    bayesMAP π W hk = ∑ y, univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ (fun i => π i * W i y) := rfl
theorem lock_def_IsContiguousPowerRay (r : Fin k → ℝ) :
    IsContiguousPowerRay R r = (r ≠ 0 ∧ (∀ i, 0 ≤ r i) ∧
    ((∃ i c, 0 < c ∧ r = fun j => if j = i then c else 0) ∨
      ∃ (c : ℝ) (L : ℕ) (lvl : Fin k → Option (Fin (L + 1))), 0 < c ∧ 1 ≤ L ∧
        (∀ t, ∃ i, lvl i = some t) ∧
        ∀ i, r i = (lvl i).elim 0 (fun t => c * R ^ t.val))) := rfl


theorem lock_thm1_decomp (hk : 2 ≤ k) (hR : 1 < R)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ l : List (ℝ × (Fin k → ℝ)),
      (∀ p ∈ l, 0 < p.1 ∧ IsContiguousPowerRay R p.2) ∧
      (∀ i, w i = (l.map (fun p => p.1 * p.2 i)).sum) ∧
      ∀ i j, max 0 (w i - R * w j) =
        (l.map (fun p => p.1 * max 0 (p.2 i - R * p.2 j))).sum :=
  BeyondRevealMixtureALDP.contiguous_power_conical_decomposition hk hR w hw


theorem lock_def_fubini (n : ℕ) :
    fubini n = Nat.strongRecOn (motive := fun _ => ℕ) n (fun m prev =>
      if m = 0 then 1 else ∑ j : Fin m, m.choose j.val * prev j.val j.isLt) := rfl

theorem lock_thm1_count (hk : 1 ≤ k) :
    (extremePatterns k).card = 2 * fubini k - 2 ^ k + k :=
  BeyondRevealMixtureALDP.extremeRayCount_eq hk


theorem lock_thm2_upper (hk : 2 ≤ k) (hR : 1 ≤ R) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (hp : IsPrior π) (hs : Antitone π) (hw : IsApproxLDP R δ W) :
    bayesMAP π W (by omega) ≤ δ + (1 - δ) * pureMAPOpt k π R (by omega) :=
  BeyondRevealMixtureALDP.nonuniform_bayes_map_upper hk hR hd hd' hp hs hw

theorem lock_thm2_attained (hk : 2 ≤ k) (hR : 1 ≤ R) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (hp : IsPrior π) (hs : Antitone π) :
    ∃ (m : ℕ) (V : Fin k → Fin m → ℝ), IsApproxLDP R δ V ∧
      bayesMAP π V (by omega) = δ + (1 - δ) * pureMAPOpt k π R (by omega) :=
  BeyondRevealMixtureALDP.nonuniform_bayes_map_attained hk hR hd hd' hp hs


theorem lock_thm4_pure_cap (hk : 2 ≤ k) (hR : 1 < R) (hw : IsPureLDP R W) :
    pureMinCondEntropy k R ≤ condEntropy (uniformPrior k) W :=
  BeyondRevealMixtureALDP.uniform_pure_shannon_capacity_bound hk hR hw


theorem lock_thm3_two_tier (hk : 2 ≤ k) (hr : 1 ≤ R)
    {a b z : ℕ} (ha : 1 ≤ a) (eq : a+b+z = k) :
    (1 - ratio z ((k : ℝ)-1)) * pureMinCondEntropy k R ≤ tierEntropy R a b :=
  BeyondRevealMixtureALDP.two_tier_plus_zeros_never_beats_reveal_mixture hk hr ha eq

theorem lock_thm3_pure_delta (hk : 2 ≤ k) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hw : IsApproxLDP 1 δ W) : mutualInfo (uniformPrior k) W ≤ δ * Real.log k :=
  BeyondRevealMixtureALDP.pure_delta_shannon_upper hk hd hd' hw


theorem lock_thm3_binary_k2 (hR : 1 ≤ R) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    {Ψ : (Fin 2 → ℝ) → ℝ} (h : IsUtility Ψ) {V : Fin 2 → Fin m → ℝ}
    (hw : IsApproxLDP R δ V) :
    utility Ψ V ≤ (1-δ) * binaryPure R Ψ + δ * binaryReveal Ψ :=
  BeyondRevealMixtureALDP.binary_k2_reveal_mixture_upper hR hd hd' h hw


theorem lock_thm4_nonuniform_ge_3 (hk : 3 ≤ k) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (p : Fin k → ℝ) (m : ℕ) (V : Fin k → Fin m → ℝ), IsPrior p ∧
      IsApproxLDP 10 δ V ∧ ∀ (n : ℕ) (U : Fin k → Fin n → ℝ), IsPureLDP 10 U →
        (1-δ) * mutualInfo p U + δ * priorEntropy p < mutualInfo p V :=
  BeyondRevealMixtureALDP.nonuniform_shannon_reveal_mixture_fails_all_k_ge_3 hk hd hd'


theorem lock_thm4_uniform_ge_10 (hk : 10 ≤ k) (hd : 0 < δ) (hd' : δ < 1) :
    let r := (k:ℝ) * ((k:ℝ)-8)
    ∃ (m : ℕ) (V : Fin k → Fin m → ℝ), IsApproxLDP r δ V ∧
      (1-δ) * pureUniformMI k r + δ * Real.log k < mutualInfo (uniformPrior k) V :=
  BeyondRevealMixtureALDP.uniform_shannon_reveal_mixture_fails_all_k_ge_10 hk hd hd'

end LockBeyondRevealMixtureALDP
