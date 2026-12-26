import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace BeyondRevealMixtureALDP
open Finset
variable {k m n : ℕ} {R δ : ℝ}

def IsPrior (π : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1

def IsChannel (W : Fin k → Fin m → ℝ) : Prop :=
  (∀ i y, 0 ≤ W i y) ∧ ∀ i, ∑ y, W i y = 1

def pairDefect (R : ℝ) (W : Fin k → Fin m → ℝ) (i j : Fin k) : ℝ :=
  ∑ y, max 0 (W i y - R * W j y)

def IsApproxLDP (R δ : ℝ) (W : Fin k → Fin m → ℝ) : Prop :=
  IsChannel W ∧ ∀ i j, i ≠ j → pairDefect R W i j ≤ δ

def IsPureLDP (R : ℝ) (W : Fin k → Fin m → ℝ) := IsApproxLDP R 0 W

def priorEntropy (π : Fin k → ℝ) := ∑ i, Real.negMulLog (π i)

def colMass (π : Fin k → ℝ) (W : Fin k → Fin m → ℝ) (y : Fin m) :=
  ∑ i, π i * W i y

def condEntropy (π : Fin k → ℝ) (W : Fin k → Fin m → ℝ) :=
  ∑ y, ((∑ i, Real.negMulLog (π i * W i y)) - Real.negMulLog (colMass π W y))

def mutualInfo (π : Fin k → ℝ) (W : Fin k → Fin m → ℝ) :=
  priorEntropy π - condEntropy π W

def uniformPrior (k : ℕ) : Fin k → ℝ :=
  fun _ => if 0 < k then (1 : ℝ) / k else 0

def bayesMAP (π : Fin k → ℝ) (W : Fin k → Fin m → ℝ) (hk : 0 < k) :=
  ∑ y, univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ (fun i => π i * W i y)

def IsContiguousPowerRay (R : ℝ) (r : Fin k → ℝ) : Prop :=
  r ≠ 0 ∧ (∀ i, 0 ≤ r i) ∧
  ((∃ i c, 0 < c ∧ r = fun j => if j = i then c else 0) ∨
    ∃ (c : ℝ) (L : ℕ) (lvl : Fin k → Option (Fin (L + 1))), 0 < c ∧ 1 ≤ L ∧
      (∀ t, ∃ i, lvl i = some t) ∧
      ∀ i, r i = (lvl i).elim 0 (fun t => c * R ^ t.val))

def RatioEdge (R : ℝ) (r : Fin k → ℝ) (i j : Fin k) :=
  r i = R * r j ∨ r j = R * r i

-- A subset of the support closed under adjacency contains every vertex
-- as soon as it contains one.
def RatioConnected (R : ℝ) (r : Fin k → ℝ) : Prop :=
  ∀ P : Fin k → Prop, (∀ i j, 0 < r i → 0 < r j → RatioEdge R r i j → P i → P j) →
    ∀ a, 0 < r a → P a → ∀ b, 0 < r b → P b

variable {r : Fin k → ℝ}

private lemma posEntry (hn : r ≠ 0) (hp : ∀ i, 0 ≤ r i) : ∃ i, 0 < r i := by
  by_contra! h
  exact hn (funext fun i => le_antisymm (h i) (hp i))

private lemma rayConnected (hR : 1 < R) (h : IsContiguousPowerRay R r) :
    RatioConnected R r := by
  intro P step a ha pa b hb
  rcases h.2.2 with ⟨i, c, _, e⟩ | ⟨c, L, lvl, hc, hL, full, e⟩
  · have eq : ∀ j, 0 < r j → j = i := by
      intro j hj
      by_contra hji
      simp [e, hji] at hj
    rwa [eq b hb, ← eq a ha]
  have hpos : 0 < R := by linarith
  have move : ∀ i j, 0 < r i → 0 < r j → RatioEdge R r i j → (P i ↔ P j) :=
    fun i j hi hj he => ⟨step i j hi hj he, step j i hj hi (Or.symm he)⟩
  obtain ⟨z, hz⟩ := full ⟨0, by omega⟩
  obtain ⟨o, ho⟩ := full ⟨1, by omega⟩
  have ez : r z = c := by simp [e z, hz]
  have eo : r o = R * c := by simp [e o, ho, mul_comm]
  have po : P z ↔ P o := move z o (ez.symm ▸ hc : 0 < r z)
    (by rw [eo]; positivity) (.inr (by rw [eo, ez]))
  have all : ∀ n : ℕ, n ≤ L → ∀ i, r i = c * R ^ n → (P z ↔ P i) := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      simp only [pow_zero, mul_one] at hi
      exact po.trans (move o i (by rw [eo]; positivity) (by rwa [hi])
        (.inl (by rw [eo, hi])))
    | succ n ih =>
      intro hn i hi
      obtain ⟨j, hj⟩ := full ⟨n, by omega⟩
      have ej : r j = c * R ^ n := by simp [e j, hj]
      exact (ih (by omega) j ej).trans (move j i (by rw [ej]; positivity)
        (by rw [hi]; positivity) (.inr (by rw [hi, ej, pow_succ]; ring)))
  have iffZ : ∀ i, 0 < r i → (P z ↔ P i) := by
    intro i hi
    cases t : lvl i with
    | none => simp [e i, t] at hi
    | some n => exact all n.val (by omega) i (by simp [e i, t])
  exact (iffZ b hb).mp ((iffZ a ha).mpr pa)

private lemma connectedRay (hR : 1 < R) (hn : r ≠ 0) (hp : ∀ i, 0 ≤ r i)
    (h : RatioConnected R r) : IsContiguousPowerRay R r := by
  classical
  refine ⟨hn, hp, ?_⟩
  obtain ⟨i, hi⟩ := posEntry hn hp
  let s := univ.filter (fun j => 0 < r j)
  have mem : ∀ j, j ∈ s ↔ 0 < r j := by simp [s]
  have hs : s.Nonempty := ⟨i, (mem i).mpr hi⟩
  obtain ⟨z, hz, lo⟩ := exists_min_image s r hs
  obtain ⟨b, hb, up⟩ := exists_max_image s r hs
  have cz := (mem z).mp hz
  have cb := (mem b).mp hb
  let P := fun j => ∃ n : ℕ, r j = r z * R ^ n ∧
    ∀ t : ℕ, t ≤ n → ∃ a, r a = r z * R ^ t
  have step : ∀ a j, 0 < r a → 0 < r j → RatioEdge R r a j → P a → P j := by
    rintro a j _ hj (edge | edge) ⟨n, en, fill⟩
    · cases n with
      | zero =>
        simp only [pow_zero, mul_one] at en
        exact False.elim ((lo j ((mem j).mpr hj)).not_gt
          (by nlinarith [mul_lt_mul_of_pos_right hR hj]))
      | succ n =>
        have e : r j = r z * R ^ n := by
          apply mul_left_cancel₀ (show R ≠ 0 by linarith)
          rw [← edge, en, pow_succ]
          ring
        exact ⟨n, e, fun t ht => fill t (by omega)⟩
    · have e : r j = r z * R ^ (n + 1) := by rw [edge, en, pow_succ]; ring
      refine ⟨n+1, e, fun t ht => ?_⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | lt
      · exact ⟨j, e⟩
      · exact fill t (by omega)
  have reach := h P step z cz ⟨0, by simp, fun t ht => ⟨z, by simp [show t = 0 by omega]⟩⟩
  obtain ⟨L, eL, full⟩ := reach b cb
  by_cases zero : L = 0
  · left
    simp only [zero, pow_zero, mul_one] at eL
    have single : ∀ j, 0 < r j → j = z := by
      apply h (fun j => j = z) _ z cz rfl
      rintro a j _ hj (he|he) rfl
      · nlinarith [lo j ((mem j).mpr hj), mul_lt_mul_of_pos_right hR hj]
      · nlinarith [up j ((mem j).mpr hj), mul_lt_mul_of_pos_right hR cz]
    refine ⟨z, r z, cz, funext fun j => ?_⟩
    split
    · exact congrArg r ‹j = z›
    · exact le_antisymm (le_of_not_gt (mt (single j) ‹j ≠ z›)) (hp j)
  right
  have inj := pow_right_strictMono₀ hR
  have levels : ∀ j, ∃ t : Option (Fin (L+1)),
      r j = t.elim 0 (fun n => r z * R ^ n.val) := by
    intro j
    by_cases hj : 0 < r j
    · obtain ⟨n, e, _⟩ := reach j hj
      have le : n ≤ L := inj.le_iff_le.mp (le_of_mul_le_mul_left
        (by rw [← e, ← eL]; exact up j ((mem j).mpr hj)) cz)
      exact ⟨some ⟨n, by omega⟩, e⟩
    exact ⟨none, le_antisymm (le_of_not_gt hj) (hp j)⟩
  choose lvl eq using levels
  refine ⟨r z, L, lvl, cz, by omega, ?_, eq⟩
  intro t
  obtain ⟨j, hj⟩ := full t.val (by omega)
  refine ⟨j, ?_⟩
  have ej := (eq j).symm.trans hj
  cases e : lvl j with
  | none =>
    rw [e] at ej
    have hpos : 0 < R := by linarith
    exact False.elim ((show 0 < r z * R ^ t.val by positivity).ne ej)
  | some u =>
    rw [e] at ej
    exact congrArg some (Fin.ext (inj.injective (mul_left_cancel₀ cz.ne' ej)))

theorem isContiguousPowerRay_iff_connected (hR : 1 < R) (hn : r ≠ 0)
    (hp : ∀ i, 0 ≤ r i) : IsContiguousPowerRay R r ↔ RatioConnected R r :=
  ⟨rayConnected hR, connectedRay hR hn hp⟩

theorem isContiguousPowerRay_extremal (hR : 1 < R) (hr : IsContiguousPowerRay R r)
    {u v : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (e : r = u + v)
    (add : ∀ i j, max 0 (r i - R * r j) =
      max 0 (u i - R * u j) + max 0 (v i - R * v j)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a • r ∧ v = b • r := by
  have sum : ∀ i, r i = u i + v i := fun i => congrFun e i
  have tight : ∀ i j, r i = R * r j → u i = R * u j := by
    intro i j h
    have a := add i j
    rw [h, sub_self, max_self] at a
    nlinarith [sum i, congrArg (R * ·) (sum j), le_max_right 0 (u i - R * u j),
      le_max_right 0 (v i - R * v j), le_max_left 0 (u i - R * u j),
      le_max_left 0 (v i - R * v j)]
  obtain ⟨z, hz⟩ := posEntry hr.1 hr.2.1
  let a := (u z) / r z
  have prop : ∀ i, u i = a * r i := by
    have step : ∀ i j, 0 < r i → 0 < r j → RatioEdge R r i j →
        u i = a * r i → u j = a * r j := by
      rintro i j _ _ (ed|ed) hi
      · apply mul_left_cancel₀ (show R ≠ 0 by linarith)
        rw [← tight i j ed, hi, ed]
        ring
      · rw [tight j i ed, hi, ed]
        ring
    intro i
    by_cases hi : 0 < r i
    · exact rayConnected hR hr (fun j => u j = a * r j) step z hz
        (div_mul_cancel₀ (u z) hz.ne').symm i hi
    have eq := le_antisymm (le_of_not_gt hi) (hr.2.1 i)
    rw [eq, mul_zero]
    linarith [sum i, hu i, hv i]
  refine ⟨a, 1-a, div_nonneg (hu z) hz.le, sub_nonneg.mpr ?_, funext prop, ?_⟩
  · exact (div_le_iff₀ hz).mpr (by linarith [sum z, hv z])
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [sum i, prop i]


private def slack {ι : Type} [Fintype ι] (F : ι → (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (w : Fin k → ℝ) := univ.filter (fun i => 0 < F i w)

private lemma endpoint {ι : Type} [Fintype ι] (F : ι → (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (w d : Fin k → ℝ) (hw : ∀ i, 0 ≤ F i w)
    (ht : ∀ i, F i w = 0 → F i d = 0) (hd : ∃ i, 0 < F i d) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c →
      (∀ i, 0 ≤ F i (c • (w - t • d))) ∧
      (slack F (c • (w - t • d))).card < (slack F w).card := by
  classical
  let s := univ.filter fun i => 0 < F i d
  have sm : ∀ i, i ∈ s ↔ 0 < F i d := by simp [s]
  obtain ⟨j, hj⟩ := hd
  let q := fun i => if 0 < F i d then (F i w) / (F i d) else 0
  obtain ⟨a, ha, least⟩ := exists_min_image s q ⟨j, (sm j).mpr hj⟩
  have da : 0 < F a d := (sm a).mp ha
  have wa : 0 < F a w := (hw a).lt_of_ne (fun h => da.ne' (ht a h.symm))
  have qa : q a = (F a w) / (F a d) := if_pos da
  have pos : 0 < q a := qa.symm ▸ div_pos wa da
  refine ⟨q a, pos, fun c hc => ?_⟩
  simp only [map_smul, map_sub, smul_eq_mul]
  constructor
  · intro i
    apply mul_nonneg hc.le
    apply sub_nonneg.mpr
    by_cases h : 0 < F i d
    · have hq := least i ((sm i).mpr h)
      rw [show q i = (F i w) / (F i d) from if_pos h] at hq
      exact (le_div_iff₀ h).mp hq
    exact (mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_gt h)).trans (hw i)
  · apply card_lt_card
    have mem : ∀ x i, i ∈ slack F x ↔ 0 < F i x := by simp [slack]
    constructor
    · intro i hi
      rw [mem] at hi ⊢
      exact (hw i).lt_of_ne fun e => by
        simp [map_smul, map_sub, ht i e.symm, ← e] at hi
    · intro sub
      have h := (mem _ a).mp (sub ((mem _ a).mpr wa))
      simp [map_smul, map_sub, qa, div_mul_cancel₀ _ da.ne'] at h

private lemma splitCone {ι : Type} [Fintype ι] (F : ι → (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (w d : Fin k → ℝ) (hw : ∀ i, 0 ≤ F i w)
    (ht : ∀ i, F i w = 0 → F i d = 0) (hp : ∃ i, 0 < F i d) (hn : ∃ i, F i d < 0) :
    ∃ u v, w = u + v ∧ (∀ i, 0 ≤ F i u) ∧ (∀ i, 0 ≤ F i v) ∧
      (slack F u).card < (slack F w).card ∧ (slack F v).card < (slack F w).card := by
  obtain ⟨a, ha, left⟩ := endpoint F w d hw ht hp
  obtain ⟨b, hb, right⟩ := endpoint F w (-d) hw
    (by intro i hi; simp [ht i hi]) (by simpa using hn)
  have pos : 0 < a + b := by positivity
  obtain ⟨hu, lu⟩ := left (b / (a + b)) (div_pos hb pos)
  obtain ⟨hv, lv⟩ := right (a / (a + b)) (div_pos ha pos)
  refine ⟨_, _, ?_, hu, hv, lu, lv⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

private lemma connectedInduction (hR : 1 ≤ R) (P : (Fin k → ℝ) → Prop)
    (zero : P 0)
    (base : ∀ w, (∀ i, 0 ≤ w i) → w ≠ 0 → RatioConnected R w → P w)
    (join : ∀ u v, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∀ i j, max 0 ((u+v) i - R * (u+v) j) =
        max 0 (u i - R * u j) + max 0 (v i - R * v j)) → P u → P v → P (u+v))
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) : P x := by
  classical
  let form (i j : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i - R • LinearMap.proj j
  let F : Fin k ⊕ Fin k × Fin k → (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim LinearMap.proj fun p =>
      if 0 ≤ form p.1 p.2 x then form p.1 p.2 else -form p.1 p.2
  have coord : ∀ w i, F (.inl i) w = w i := fun _ _ => rfl
  have pair : ∀ w i j, F (.inr (i,j)) w =
      if 0 ≤ x i - R * x j then w i - R * w j else -(w i - R * w j) := by
    intro w i j
    simp [F, form]
    split <;> simp
  suffices general : ∀ w, (∀ i, 0 ≤ F i w) → P w by
    apply general x
    rintro (i | ⟨i,j⟩)
    · exact hx i
    · rw [pair]; split <;> linarith
  intro w
  induction w using WellFounded.induction (measure (fun w => (slack F w).card)).wf with
  | h w ih =>
    intro hw
    have nn : ∀ i, 0 ≤ w i := fun i => hw (.inl i)
    by_cases hz : w = 0
    · rwa [hz]
    by_cases hc : RatioConnected R w
    · exact base w nn hz hc
    unfold RatioConnected at hc
    push Not at hc
    obtain ⟨S, closed, a, ha, sa, b, hb, sb⟩ := hc
    let d := fun i => if S i then w i else -w i
    have tight : ∀ i j, w i = R * w j → d i = R * d j := by
      intro i j e
      by_cases hj : 0 < w j
      · have hi : 0 < w i := by rw [e]; exact mul_pos (by linarith) hj
        have iff : S i ↔ S j :=
          ⟨closed i j hi hj (.inl e), closed j i hj hi (.inr e)⟩
        simp [d, iff, e, mul_ite]
      have h := le_antisymm (le_of_not_gt hj) (nn j)
      simp [d, e, h]
    have active : ∀ t, F t w = 0 → F t d = 0 := by
      rintro (i | ⟨i,j⟩)
      · rw [coord, coord]; intro h; simp [d, h]
      rw [pair, pair]
      split <;> intro e <;> rw [tight i j (by linarith)] <;> simp
    obtain ⟨u, v, ew, hu, hv, lu, lv⟩ := splitCone F w d hw active
      ⟨.inl a, by rw [coord]; simp [d, sa, ha]⟩
      ⟨.inl b, by rw [coord]; simp [d, sb, hb]⟩
    rw [ew]
    refine join u v (fun i => hu (.inl i)) (fun i => hv (.inl i)) ?_
      (ih u lu hu) (ih v lv hv)
    intro i j
    have au := hu (.inr (i,j))
    have av := hv (.inr (i,j))
    rw [pair] at au av
    simp only [Pi.add_apply]
    split at au <;> rename_i cond
    · rw [if_pos cond] at av
      rw [max_eq_right au, max_eq_right av, max_eq_right (by linarith : 0 ≤
        u i + v i - R * (u j + v j))]
      ring
    · rw [if_neg cond] at av
      rw [max_eq_left (by linarith : u i + v i - R * (u j + v j) ≤ 0),
        max_eq_left (by linarith : u i - R * u j ≤ 0),
        max_eq_left (by linarith : v i - R * v j ≤ 0), add_zero]

theorem contiguous_power_conical_decomposition (_hk : 2 ≤ k) (hR : 1 < R)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ l : List (ℝ × (Fin k → ℝ)),
      (∀ p ∈ l, 0 < p.1 ∧ IsContiguousPowerRay R p.2) ∧
      (∀ i, w i = (l.map (fun p => p.1 * p.2 i)).sum) ∧
      ∀ i j, max 0 (w i - R * w j) =
        (l.map (fun p => p.1 * max 0 (p.2 i - R * p.2 j))).sum := by
  apply connectedInduction hR.le _ _ _ _ w hw
  · exact ⟨[], by simp⟩
  · intro w hp hn hc
    exact ⟨[(1,w)], by simp [connectedRay hR hn hp hc]⟩
  · intro u v hpu hpv add hu hv
    obtain ⟨l, hl, el, dl⟩ := hu
    obtain ⟨s, hs, es, ds⟩ := hv
    refine ⟨l ++ s, ?_, ?_, ?_⟩
    · intro p h
      exact (List.mem_append.mp h).elim (hl p) (hs p)
    · intro i
      rw [Pi.add_apply, el i, es i, List.map_append, List.sum_append]
    · intro i j
      rw [add, dl, ds, List.map_append, List.sum_append]


def IsUtility (Ψ : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ c : ℝ, 0 ≤ c → ∀ w, (∀ i, 0 ≤ w i) → Ψ (c • w) = c * Ψ w) ∧
  ∀ u v, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → Ψ (u+v) ≤ Ψ u + Ψ v

def utility (Ψ : (Fin k → ℝ) → ℝ) (W : Fin k → Fin m → ℝ) :=
  ∑ y, Ψ fun i => W i y

private lemma sumUtility {Ψ : (Fin k → ℝ) → ℝ} (h : IsUtility Ψ)
    {ι : Type} (s : Finset ι) (V : ι → Fin k → ℝ) (hv : ∀ y i, 0 ≤ V y i) :
    Ψ (∑ y ∈ s, V y) ≤ ∑ y ∈ s, Ψ (V y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := h.1 0 le_rfl 0 (fun _ => le_rfl)
    simp at hz
    simp [hz]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    refine (h.2 _ _ (hv a) ?_).trans (add_le_add le_rfl ih)
    intro i
    rw [Finset.sum_apply]
    exact sum_nonneg fun j _ => hv j i

private lemma listSum {α : Type} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
    congrArg (fun s => (List.map f s).sum) (List.ofFn_get l).symm

theorem convex_homog_channel_reduction (hk : 2 ≤ k) (hR : 1 < R)
    {Ψ : (Fin k → ℝ) → ℝ} (h : IsUtility Ψ)
    {W : Fin k → Fin m → ℝ} (hw : IsApproxLDP R δ W) :
    ∃ n, ∃ V : Fin k → Fin n → ℝ, IsApproxLDP R δ V ∧
      (∀ y, ∃ a r, 0 < (a : ℝ) ∧ IsContiguousPowerRay R r ∧ ∀ i, V i y = a * r i) ∧
      utility Ψ W ≤ utility Ψ V := by
  classical
  choose l ray row defect using fun y =>
    contiguous_power_conical_decomposition hk hR (fun i => W i y) (fun i => hw.1.1 i y)
  let Y := Σ y : Fin m, Fin (l y).length
  let col (y : Fin m) (t : Fin (l y).length) :=
    ((l y).get t).1 • ((l y).get t).2
  have pos : ∀ y t i, 0 ≤ col y t i := by
    intro y t i
    obtain ⟨ha, hr⟩ := ray y _ ((l y).get_mem t)
    exact mul_nonneg ha.le (hr.2.1 i)
  let e := (Fintype.equivFin Y).symm
  let V := fun i y => col (e y).1 (e y).2 i
  have pack : ∀ f : (Fin k → ℝ) → ℝ,
      (∑ y, f (fun i => V i y)) = ∑ y, ∑ t, f (col y t) := by
    intro f
    exact (Fintype.sum_equiv e _ (fun z => f (col z.1 z.2)) (fun _ => rfl)).trans
      (Fintype.sum_sigma _)
  have recov : ∀ y, (fun i => W i y) = ∑ t, col y t := by
    intro y
    ext i
    rw [Finset.sum_apply, row y i, listSum]
    rfl
  refine ⟨_, V, ⟨⟨fun i y => pos _ _ i, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i
    refine (pack (fun w => w i)).trans ((sum_congr rfl ?_).trans (hw.1.2 i))
    intro y _
    exact (congrFun (recov y) i |>.trans (Finset.sum_apply i _ _)).symm
  · intro i j hij
    apply le_of_eq_of_le _ (hw.2 i j hij)
    refine (pack (fun w => max 0 (w i - R * w j))).trans (sum_congr rfl ?_)
    intro y _
    rw [defect y i j, listSum]
    refine sum_congr rfl fun t _ => ?_
    have ha := (ray y _ ((l y).get_mem t)).1
    simp only [col, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ha.le, mul_zero]
    congr 1
    ring
  · intro y
    exact ⟨_, _, (ray _ _ ((l (e y).1).get_mem (e y).2)).1,
      (ray _ _ ((l (e y).1).get_mem (e y).2)).2, fun _ => rfl⟩
  · unfold utility
    rw [pack Ψ]
    apply sum_le_sum
    intro y _
    rw [recov]
    exact sumUtility h _ _ (pos y)

private lemma purePoint (hR : 1 ≤ R) {W : Fin k → Fin m → ℝ} (hw : IsPureLDP R W)
    (i j : Fin k) (y : Fin m) : W i y ≤ R * W j y := by
  by_cases e : i = j
  · subst j
    exact le_mul_of_one_le_left (hw.1.1 i y) hR
  apply sub_nonpos.mp
  exact (le_max_right 0 _).trans ((single_le_sum
    (f := fun t => max 0 (W i t - R * W j t)) (fun _ _ => le_max_left _ _)
    (mem_univ y)).trans (hw.2 i j e))

def IsTwoTier (R : ℝ) (w : Fin k → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (∃ i, w i = c) ∧ (∃ i, w i = R * c) ∧ ∀ i, w i = c ∨ w i = R * c

private lemma pureRay (hk : 2 ≤ k) (hR : 1 < R) (hr : IsContiguousPowerRay R r)
    (pure : ∀ i j, r i ≤ R * r j) : IsTwoTier R r := by
  have pos : ∀ i, 0 < r i := by
    obtain ⟨a, ha⟩ := posEntry hr.1 hr.2.1
    intro i
    exact pos_of_mul_pos_right (ha.trans_le (pure a i)) (by linarith : 0 ≤ R)
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨z, _, lo⟩ := exists_min_image univ r univ_nonempty
  have low : ∀ i, r z ≤ r i := fun i => lo i (mem_univ i)
  have edge : ∀ i j, r i = R * r j → r i = R * r z ∧ r j = r z := by
    intro i j h
    have le := mul_le_mul_of_nonneg_left (low j) (by linarith : 0 ≤ R)
    have eq := le_antisymm (pure i z) (le.trans_eq h.symm)
    exact ⟨eq, mul_left_cancel₀ (show R ≠ 0 by linarith) (h.symm.trans eq)⟩
  have conn := rayConnected hR hr
  refine ⟨r z, pos z, ⟨z,rfl⟩, ?_, ?_⟩
  · by_contra! h
    obtain ⟨a, ha⟩ := exists_ne z
    apply ha
    refine conn (fun i => i = z) ?_ z (pos z) rfl a (pos a)
    rintro i j _ _ (e|e) _
    · exact False.elim (h i (edge i j e).1)
    · exact False.elim (h j (edge j i e).1)
  · intro i
    refine conn (fun j => r j = r z ∨ r j = R * r z) ?_ z (pos z) (.inl rfl) i (pos i)
    rintro a b _ _ (e|e) _
    · exact .inl (edge a b e).2
    · exact .inr (edge b a e).1

theorem pure_ldp_two_tier_reduction (hk : 2 ≤ k) (hR : 1 < R)
    {Ψ : (Fin k → ℝ) → ℝ} (h : IsUtility Ψ)
    {W : Fin k → Fin m → ℝ} (hw : IsPureLDP R W) :
    ∃ (n : ℕ) (V : Fin k → Fin n → ℝ), IsPureLDP R V ∧
      (∀ y, IsTwoTier R (fun i => V i y)) ∧ utility Ψ W ≤ utility Ψ V := by
  obtain ⟨n,V,hv,ray,dom⟩ := convex_homog_channel_reduction hk hR h hw
  refine ⟨n,V,hv,fun y => ?_,dom⟩
  obtain ⟨a,r,ha,hr,e⟩ := ray y
  have pure : ∀ i j, r i ≤ R * r j := by
    intro i j
    apply le_of_mul_le_mul_left _ ha
    rw [← e, mul_left_comm, ← e]
    exact purePoint hR.le hv i j y
  obtain ⟨c,hc,⟨i,hi⟩,⟨j,hj⟩,levels⟩ := pureRay hk hR hr pure
  refine ⟨a*c, mul_pos ha hc, ⟨i, by simp only [e, hi]⟩, ⟨j, by simp only [e, hj, mul_left_comm]⟩, ?_⟩
  intro t
  simp only [e, mul_left_comm R]
  exact (levels t).imp (congrArg (a * ·)) (congrArg (a * ·))


-- The summation index is the size remaining after the first block.
def fubini (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n fun m prev =>
    if m = 0 then 1 else ∑ j : Fin m, m.choose j.val * prev j.val j.isLt

private lemma fubini_step {n : ℕ} (hn : n ≠ 0) :
    fubini n = ∑ j ∈ range n, n.choose j * fubini j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => n.choose j * fubini j)]
  unfold fubini
  rw [Nat.strongRecOn_eq, if_neg hn]

theorem fubini_values : fubini 2 = 3 ∧ fubini 3 = 13 ∧ fubini 4 = 75 ∧ fubini 5 = 541 := by
  have z : fubini 0 = 1 := by rw [fubini, Nat.strongRecOn_eq, if_pos rfl]
  have o : fubini 1 = 1 := by rw [fubini_step (by decide), sum_range_succ]; simp [z]
  have t : fubini 2 = 3 := by
    rw [fubini_step (by decide)]
    norm_num [sum_range_succ, z, o, Nat.choose]
  have th : fubini 3 = 13 := by
    rw [fubini_step (by decide)]
    norm_num [sum_range_succ, z, o, t, Nat.choose]
  have f : fubini 4 = 75 := by
    rw [fubini_step (by decide)]
    norm_num [sum_range_succ, z, o, t, th, Nat.choose]
  refine ⟨t,th,f,?_⟩
  rw [fubini_step (by decide)]
  norm_num [sum_range_succ, z, o, t, th, f, Nat.choose]

-- Each entry is the support remaining above a level. Strict inclusion
-- makes each level nonempty. The final empty set ends the pattern.
def stairs : ℕ → Finset (Fin k) → Finset (List (Finset (Fin k)))
  | 0, s => if s = ∅ then {[]} else ∅
  | n+1, s => if s = ∅ then {[]} else
      s.ssubsets.biUnion fun t => (stairs n t).image (List.cons t)

private lemma stairs_empty (n : ℕ) : stairs n (∅ : Finset (Fin k)) = {[]} := by
  cases n <;> simp [stairs]

private lemma stairCount (n : ℕ) (s : Finset (Fin k)) (h : s.card ≤ n) :
    (stairs n s).card = fubini s.card := by
  have z : fubini 0 = 1 := by rw [fubini, Nat.strongRecOn_eq, if_pos rfl]
  induction n generalizing s with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [e, stairs_empty, z]
  | succ n ih =>
    by_cases e : s = ∅
    · simp [e, stairs_empty, z]
    rw [stairs, if_neg e, card_biUnion]
    · calc
        _ = ∑ t ∈ s.ssubsets, fubini t.card := by
          apply sum_congr rfl
          intro t ht
          have lt := card_lt_card (mem_ssubsets.mp ht)
          rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih t (by omega)]
        _ = fubini s.card := by
          have eq := sum_powerset_apply_card fubini (x := s)
          rw [← sum_erase_add _ _ (show s ∈ s.powerset from mem_powerset.mpr (Subset.refl _)),
            sum_range_succ] at eq
          simp only [Nat.choose_self, smul_eq_mul, one_mul] at eq
          exact (Nat.add_right_cancel eq).trans (fubini_step (by simpa using e)).symm
    · intro a _ b _ ne
      apply disjoint_left.mpr
      intro l ha hb
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,_,eq⟩ := mem_image.mp hb
      exact ne (List.cons.inj eq).1.symm

def multilevel (s : Finset (Fin k)) :=
  (stairs k s).erase (if s = ∅ then [] else [∅])

def extremePatterns (k : ℕ) :=
  (univ : Finset (Fin k)).disjSum
    ((univ : Finset (Fin k)).powerset.sigma (α := fun _ => List (Finset (Fin k))) multilevel)

theorem extremeRayCount_eq (hk : 1 ≤ k) :
    (extremePatterns k).card = 2 * fubini k - 2 ^ k + k := by
  let s := (univ : Finset (Fin k))
  have size : s.card = k := by simp [s]
  have part (t : Finset (Fin k)) : (multilevel t).card + 1 = fubini t.card := by
    rw [← stairCount k t (by simpa using card_le_univ t)]
    apply card_erase_add_one
    by_cases e : t = ∅
    · simp [e, stairs_empty]
    rw [if_neg e]
    suffices ∀ n : ℕ, 1 ≤ n → [∅] ∈ stairs n t from this k hk
    rintro (_|n) hn
    · omega
    ·
      rw [stairs, if_neg e]
      exact mem_biUnion.mpr ⟨∅, mem_ssubsets.mpr (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr e)),
        mem_image.mpr ⟨[], by simp [stairs_empty], rfl⟩⟩
  have total := sum_powerset_apply_card fubini (x := s)
  rw [size, sum_range_succ] at total
  simp only [Nat.choose_self, smul_eq_mul, one_mul] at total
  rw [← fubini_step (by omega)] at total
  have count := (sum_congr (s₁ := s.powerset) rfl (fun t _ => part t)).trans total
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_powerset, size] at count
  rw [extremePatterns, card_disjSum, card_sigma, size, add_comm k, two_mul, ← count,
    Nat.add_sub_cancel]

def purePatterns (k : ℕ) := (univ : Finset (Fin k)).ssubsets.erase ∅

theorem pureExtremeRayCount_eq (hk : 2 ≤ k) : (purePatterns k).card = 2 ^ k - 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [purePatterns, card_erase_of_mem (mem_ssubsets.mpr (empty_ssubset.mpr univ_nonempty)),
    ssubsets, card_erase_of_mem (mem_powerset.mpr (Subset.refl _)), card_powerset,
    card_univ, Fintype.card_fin, Nat.sub_sub]


def ratio (a b : ℝ) : ℝ := if 0 < b then a / b else 0

def prefixValue (π : Fin k → ℝ) (R : ℝ) (j : Fin k) :=
  ratio (R * ∑ i ∈ Iic j, π i) (R + j.val)

def pureMAPOpt (k : ℕ) (π : Fin k → ℝ) (R : ℝ) (hk : 0 < k) :=
  univ.sup' ⟨⟨0,hk⟩, mem_univ _⟩ (prefixValue π R)

variable {π : Fin k → ℝ} {W : Fin k → Fin m → ℝ}

private lemma mapExcess (hk : 0 < k) (hR : 1 ≤ R) (hp : IsPrior π) (hs : Antitone π) :
    let V := pureMAPOpt k π R hk
    0 ≤ V ∧ (∑ i, max 0 (R * π i - V)) ≤ (R - 1) * V := by
  intro V
  have pos : 0 < R := by linarith
  have bound (j : Fin k) : R * (∑ i ∈ Iic j, π i) ≤ V * (R + j.val) := by
    have h : prefixValue π R j ≤ V := le_sup' _ (mem_univ j)
    have den : 0 < R + j.val := by positivity
    simp only [prefixValue, ratio, if_pos den] at h
    exact (div_le_iff₀ den).mp h
  have v : 0 ≤ V := by
    let j : Fin k := ⟨0,hk⟩
    exact nonneg_of_mul_nonneg_left ((mul_nonneg pos.le (sum_nonneg
      (fun i _ => hp.1 i))).trans (bound j)) (by positivity)
  refine ⟨v, ?_⟩
  let s := univ.filter (fun i => V < R * π i)
  by_cases ne : s.Nonempty
  · let j := s.max' ne
    have mj := (mem_filter.mp (s.max'_mem ne)).2
    have eq : ∀ i, max 0 (R * π i - V) = if i ≤ j then R * π i - V else 0 := by
      intro i
      split
      · rename_i h
        exact max_eq_right (sub_nonneg.mpr (mj.le.trans (mul_le_mul_of_nonneg_left (hs h) pos.le)))
      · rename_i h
        exact max_eq_left (sub_nonpos.mpr (le_of_not_gt (fun lt =>
          h (le_max' s i (mem_filter.mpr ⟨mem_univ _, lt⟩)))))
    have filt : univ.filter (fun i => i ≤ j) = Iic j := by ext; simp
    simp_rw [eq]
    rw [← sum_filter, filt, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Fin.card_Iic]
    push_cast
    linarith [bound j]
  · have eq : ∀ i, max 0 (R * π i - V) = 0 := fun i =>
      max_eq_left (sub_nonpos.mpr (le_of_not_gt fun lt =>
        ne ⟨i, mem_filter.mpr ⟨mem_univ _, lt⟩⟩))
    simp only [eq, sum_const_zero]
    exact mul_nonneg (sub_nonneg.mpr hR) v

private lemma mapBudget (hk : 0 < k) (hR : 1 ≤ R) (hd : δ ≤ 1) (hp : IsPrior π)
    (hs : Antitone π) (t : Fin k → ℝ) (nn : ∀ i, 0 ≤ t i)
    (budget : ∀ j, 0 < t j → (∑ i, t i) + (R - 1) * t j ≤ R * (1 - δ)) :
    ∑ i, π i * t i ≤ (1 - δ) * pureMAPOpt k π R hk := by
  let V := pureMAPOpt k π R hk
  obtain ⟨v,excess⟩ := mapExcess hk hR hp hs
  obtain ⟨j,_,top⟩ := exists_max_image univ t ⟨⟨0,hk⟩,mem_univ _⟩
  by_cases hj : 0 < t j
  · apply le_of_mul_le_mul_left _ (show 0 < R by linarith)
    calc
      _ ≤ ∑ i, (V * t i + max 0 (R * π i - V) * t j) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        have h := mul_le_mul (le_max_right 0 (R * π i - V)) (top i (mem_univ _))
          (nn i) (le_max_left _ _)
        linarith
      _ ≤ V * (∑ i, t i) + (R - 1) * V * t j := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right excess (nn j))
      _ ≤ _ := by
        change _ ≤ R * ((1 - δ) * V)
        nlinarith only [mul_le_mul_of_nonneg_left (budget j hj) v]
  · have eq : ∀ i, t i = 0 := fun i => le_antisymm
      ((top i (mem_univ i)).trans (le_of_not_gt hj)) (nn i)
    simp only [eq, mul_zero, sum_const_zero]
    exact mul_nonneg (sub_nonneg.mpr hd) v

theorem nonuniform_bayes_map_upper (hk : 2 ≤ k) (hR : 1 ≤ R) (_hd : 0 ≤ δ)
    (hd : δ ≤ 1) (hp : IsPrior π) (hs : Antitone π) (hw : IsApproxLDP R δ W) :
    bayesMAP π W (by omega) ≤ δ + (1 - δ) * pureMAPOpt k π R (by omega) := by
  classical
  have nk : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩, mem_univ _⟩
  choose g _ hg using fun y => exists_mem_eq_sup' nk (fun i => π i * W i y)
  let A (i j : Fin k) := ∑ y, if g y = i then W j y else 0
  have row (j : Fin k) : ∑ i, A i j = 1 := by
    unfold A
    rw [sum_comm]
    simpa using hw.1.2 j
  have eq : bayesMAP π W (by omega) = ∑ i, π i * A i i := by
    unfold bayesMAP A
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm (s := (univ : Finset (Fin k)))]
    exact sum_congr rfl fun y _ => by simpa using hg y
  let t (i : Fin k) := max 0 (A i i - δ)
  have nn (i) : 0 ≤ t i := le_max_left _ _
  have bound (j : Fin k) (hj : 0 < t j) :
      (∑ i, t i) + (R - 1) * t j ≤ R * (1 - δ) := by
    have tj : t j = A j j - δ := max_eq_right (by
      unfold t at hj
      exact (lt_of_not_ge (fun h => hj.ne (max_eq_left h).symm)).le)
    have pt (i : Fin k) :
        t i + (if i = j then (R - 1) * t j + R * δ else 0) ≤ R * A i j := by
      split
      · subst i
        rw [tj]
        exact le_of_eq (by ring)
      rename_i ne
      rw [add_zero]
      have h : A i i - R * A i j ≤ pairDefect R W i j := by
        unfold A pairDefect
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_le_sum
        intro y _
        split
        · exact le_max_right _ _
        · rw [mul_zero, sub_zero]; exact le_max_left _ _
      apply max_le
      · apply mul_nonneg (by linarith : 0 ≤ R)
        exact sum_nonneg fun y _ => ite_nonneg (hw.1.1 j y) le_rfl
      · linarith [hw.2 i j ne]
    have big := sum_le_sum (s := univ) (fun i _ => pt i)
    rw [sum_add_distrib, ← mul_sum, row, sum_ite_eq', if_pos (mem_univ _)] at big
    linarith
  rw [eq]
  calc
    _ ≤ ∑ i, (π i * δ + π i * t i) := by
      apply sum_le_sum
      intro i _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by unfold t; linarith [le_max_right 0 (A i i - δ)]) (hp.1 i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hp.2, one_mul]
      exact add_le_add le_rfl (mapBudget (by omega) hR hd hp hs t nn bound)


variable {V : Fin k → Fin n → ℝ} {a b ε : ℝ}

def mix (a b : ℝ) (W : Fin k → Fin m → ℝ) (V : Fin k → Fin n → ℝ)
    (i : Fin k) (y : Fin (m+n)) :=
  Sum.elim (fun t => a * W i t) (fun t => b * V i t) (finSumFinEquiv.symm y)

private lemma mix_sum (a b : ℝ) (W : Fin k → Fin m → ℝ) (V : Fin k → Fin n → ℝ)
    (f : (Fin k → ℝ) → ℝ) :
    utility f (mix a b W V) =
      (∑ y, f (fun i => a * W i y)) + ∑ y, f (fun i => b * V i y) := by
  let g := fun y : Fin m ⊕ Fin n =>
    f (fun i => Sum.elim (fun t => a * W i t) (fun t => b * V i t) y)
  exact (Fintype.sum_equiv finSumFinEquiv.symm _ g (fun _ => rfl)).trans (Fintype.sum_sum_type g)

private lemma mix_ldp (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hw : IsApproxLDP R δ W) (hv : IsApproxLDP R ε V) :
    IsApproxLDP R (a * δ + b * ε) (mix a b W V) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i y
    unfold mix
    cases finSumFinEquiv.symm y with
    | inl t => exact mul_nonneg ha (hw.1.1 i t)
    | inr t => exact mul_nonneg hb (hv.1.1 i t)
  · intro i
    refine (mix_sum a b W V (fun w => w i)).trans ?_
    rw [← mul_sum, ← mul_sum, hw.1.2, hv.1.2, mul_one, mul_one, hab]
  intro i j ne
  refine le_of_eq_of_le (mix_sum a b W V (fun w => max 0 (w i - R * w j))) ?_
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hw.2 i j ne) ha)
    (mul_le_mul_of_nonneg_left (hv.2 i j ne) hb))
  unfold pairDefect
  rw [mul_sum, mul_sum]
  apply add_le_add <;> apply sum_le_sum <;> intro t _
  · rw [mul_max_of_nonneg _ _ ha, mul_zero, mul_sub, mul_left_comm a R]
  · rw [mul_max_of_nonneg _ _ hb, mul_zero, mul_sub, mul_left_comm b R]

def reveal (k : ℕ) (i y : Fin k) : ℝ := if i = y then 1 else 0

private lemma reveal_ldp (hR : 1 ≤ R) : IsApproxLDP R 1 (reveal k) := by
  have nn (i y : Fin k) : 0 ≤ reveal k i y := ite_nonneg zero_le_one le_rfl
  have row (i : Fin k) : ∑ y, reveal k i y = 1 := by simp [reveal]
  refine ⟨⟨nn,row⟩, fun i j _ => le_trans ?_ (row i).le⟩
  exact sum_le_sum fun y _ => max_le (nn i y)
    (sub_le_self _ (mul_nonneg (by linarith : 0 ≤ R) (nn j y)))

private def rr (R : ℝ) (j i y : Fin k) :=
  ratio ((if y ≤ j then 1 else 0) + (if y = min i j then R-1 else 0)) (R + j.val)

private lemma rr_pure (j : Fin k) (hR : 1 ≤ R) : IsPureLDP R (rr R j) := by
  have pos : 0 < R := by linarith
  have den : 0 < R + j.val := by positivity
  have nn (i y : Fin k) : 0 ≤ rr R j i y := by
    simp only [rr, ratio, if_pos den]
    exact div_nonneg (add_nonneg (ite_nonneg zero_le_one le_rfl)
      (ite_nonneg (sub_nonneg.mpr hR) le_rfl)) den.le
  refine ⟨⟨nn, fun i => ?_⟩, ?_⟩
  · have eq : univ.filter (fun y => y ≤ j) = Iic j := by ext; simp
    simp only [rr, ratio, if_pos den, ← sum_div, sum_add_distrib, sum_boole, eq,
      Fin.card_Iic, sum_ite_eq', mem_univ, if_true]
    push_cast
    apply (div_eq_iff den.ne').mpr
    ring
  intro i l _
  apply le_of_eq
  apply sum_eq_zero
  intro y _
  apply max_eq_left
  apply sub_nonpos.mpr
  by_cases hy : y ≤ j
  · simp only [rr, ratio, if_pos den, if_pos hy, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ den.le
    split_ifs <;> nlinarith
  · have ne (i : Fin k) : y ≠ min i j := fun e => hy (e.le.trans (min_le_right _ _))
    simp [rr, ratio, hy, ne]

theorem nonuniform_bayes_map_attained (hk : 2 ≤ k) (hR : 1 ≤ R) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (hp : IsPrior π) (hs : Antitone π) :
    ∃ (m : ℕ) (W : Fin k → Fin m → ℝ), IsApproxLDP R δ W ∧
      bayesMAP π W (by omega) = δ + (1 - δ) * pureMAPOpt k π R (by omega) := by
  have nk : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩, mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' nk (prefixValue π R)
  have hc := mix_ldp hd (sub_nonneg.mpr hd') (by ring)
    (reveal_ldp (k := k) hR) (rr_pure j hR)
  rw [mul_one, mul_zero, add_zero] at hc
  refine ⟨_,_,hc,le_antisymm (nonuniform_bayes_map_upper hk hR hd hd' hp hs hc) ?_⟩
  let f := fun w : Fin k → ℝ => univ.sup' nk (fun i => π i * w i)
  apply le_of_le_of_eq _ (mix_sum δ (1-δ) (reveal k) (rr R j) f).symm
  apply add_le_add
  · calc
      δ = ∑ i, π i * δ := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        exact le_trans (by simp [reveal] : π i * δ ≤ π i * (δ * reveal k i i))
          (le_sup' (fun t => π t * (δ * reveal k t i)) (mem_univ i))
  have pos : 0 < R := by linarith
  have den : 0 < R + j.val := by positivity
  change (1-δ) * (univ.sup' nk (prefixValue π R)) ≤ _
  rw [hj]
  calc
    _ = ∑ i ∈ Iic j, π i * ((1-δ) * rr R j i i) := by
      simp only [prefixValue, ratio, if_pos den]
      rw [mul_sum, sum_div, mul_sum]
      apply sum_congr rfl
      intro i hi
      have le := mem_Iic.mp hi
      simp only [rr, ratio, if_pos den, if_pos le, min_eq_left le, if_true]
      ring
    _ ≤ ∑ i, π i * ((1-δ) * rr R j i i) := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => mul_nonneg (hp.1 i)
        (mul_nonneg (sub_nonneg.mpr hd') ((rr_pure j hR).1.1 i i)))
    _ ≤ _ := sum_le_sum fun i _ =>
      le_sup' (fun t => π t * ((1-δ) * rr R j t i)) (mem_univ i)


def entropyMass (x : Fin k → ℝ) :=
  (∑ i, Real.negMulLog (x i)) - Real.negMulLog (∑ i, x i)

private lemma entropy_scale (c : ℝ) (x : Fin k → ℝ) :
    entropyMass (fun i => c * x i) = c * entropyMass x := by
  unfold entropyMass
  rw [← mul_sum]
  simp only [Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

private lemma entropy_super {x y : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    entropyMass x + entropyMass y ≤ entropyMass (x+y) := by
  let X := ∑ i, x i
  let Y := ∑ i, y i
  have xn : 0 ≤ X := sum_nonneg fun i _ => hx i
  have yn : 0 ≤ Y := sum_nonneg fun i _ => hy i
  by_cases xp : 0 < X
  · by_cases yp : 0 < Y
    · have hp : 0 < X + Y := by positivity
      have pt (i : Fin k) :
          Real.negMulLog (x i) + Real.negMulLog (y i) -
          ((x i) / X * Real.negMulLog X + (y i) / Y * Real.negMulLog Y) ≤
          Real.negMulLog (x i + y i) - ((x i + y i) / (X + Y)) * Real.negMulLog (X + Y) := by
        have h := Real.concaveOn_negMulLog.2 (show x i / X ∈ Set.Ici 0 from div_nonneg (hx i) xn)
          (show y i / Y ∈ Set.Ici 0 from div_nonneg (hy i) yn)
          (div_nonneg xn hp.le) (div_nonneg yn hp.le)
          (show X / (X + Y) + Y / (X + Y) = 1 by rw [← add_div, div_self hp.ne'])
        simp only [smul_eq_mul] at h
        rw [show X / (X + Y) * (x i / X) + Y / (X + Y) * (y i / Y) =
          (x i + y i) / (X + Y) by field_simp] at h
        have prod (c d : ℝ) (hd : 0 < d) :
            Real.negMulLog c = (c / d) * Real.negMulLog d + d * Real.negMulLog (c / d) := by
          rw [← Real.negMulLog_mul, mul_div_cancel₀ _ hd.ne']
        have h' := mul_le_mul_of_nonneg_left h hp.le
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne', ← mul_assoc (X+Y),
          mul_div_cancel₀ _ hp.ne'] at h'
        linarith only [h', prod (x i) X xp, prod (y i) Y yp, prod (x i + y i) (X+Y) hp]
      have h := sum_le_sum (s := univ) (fun i _ => pt i)
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div] at h
      dsimp [X,Y] at h xp yp hp
      rw [div_self xp.ne', div_self yp.ne', div_self hp.ne'] at h
      unfold entropyMass
      simp only [Pi.add_apply, sum_add_distrib]
      linarith
    have e : y = 0 := funext fun i =>
      (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hy j)).mp
        (le_antisymm (le_of_not_gt yp) yn) i (mem_univ i)
    simp [e, entropyMass]
  have e : x = 0 := funext fun i =>
    (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hx j)).mp
      (le_antisymm (le_of_not_gt xp) xn) i (mem_univ i)
  simp [e, entropyMass]

def shannon (π : Fin k → ℝ) (w : Fin k → ℝ) := -entropyMass (fun i => π i * w i)

theorem shannon_utility (hp : IsPrior π) : IsUtility (shannon π) := by
  constructor
  · intro c _ w _
    simp only [shannon, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, entropy_scale, mul_neg]
  · intro u v hu hv
    have h := entropy_super (fun i => mul_nonneg (hp.1 i) (hu i))
      (fun i => mul_nonneg (hp.1 i) (hv i))
    rw [← neg_le_neg_iff, neg_add] at h
    simpa only [shannon, Pi.add_apply, mul_add, Pi.add_def] using h

private lemma cond_util : utility (shannon π) W = -condEntropy π W := by
  simp [utility, shannon, entropyMass, condEntropy, colMass]

private lemma mix_cond (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : IsPrior π)
    (hw : IsChannel W) (hv : IsChannel V) :
    condEntropy π (mix a b W V) = a * condEntropy π W + b * condEntropy π V := by
  have h := mix_sum a b W V (shannon π)
  have scale {c : ℝ} (hc : 0 ≤ c) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
      shannon π (fun i => c * x i) = c * shannon π x := (shannon_utility hp).1 c hc x hx
  have u := fun y => scale ha (fun i => W i y) (fun i => hw.1 i y)
  have v := fun y => scale hb (fun i => V i y) (fun i => hv.1 i y)
  simp_rw [u, v, ← mul_sum] at h
  change utility _ _ = a * utility (shannon π) W + b * utility (shannon π) V at h
  rw [cond_util, cond_util, cond_util] at h
  linarith

private lemma reveal_cond (π : Fin k → ℝ) : condEntropy π (reveal k) = 0 := by
  unfold condEntropy colMass
  apply sum_eq_zero
  intro y _
  simp [reveal, mul_ite, apply_ite Real.negMulLog]

private lemma uniform_prior (hk : 0 < k) : IsPrior (uniformPrior k) := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro i
    simp only [uniformPrior, if_pos hk]
    positivity
  · simp [uniformPrior, hk, pos.ne']

private lemma uniform_entropy (hk : 0 < k) : priorEntropy (uniformPrior k) = Real.log k := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  simp [priorEntropy, uniformPrior, hk, Real.negMulLog_def, pos.ne']

private lemma uniform_cond (hk : 0 < k) (W : Fin k → Fin m → ℝ) :
    condEntropy (uniformPrior k) W = (1 : ℝ) / k * ∑ y, entropyMass (fun i => W i y) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simpa only [uniformPrior, if_pos hk, colMass, entropyMass] using
    entropy_scale ((1 : ℝ) / k) (fun i => W i y)

def tierEntropy (R A B : ℝ) :=
  let D := A * R + B
  if 0 < D ∧ 0 < R then Real.log D - ratio (A * R * Real.log R) D else 0

def pureSubsetCondEntropy (k m : ℕ) (R : ℝ) :=
  tierEntropy R m ((k : ℝ) - (m : ℝ))

def pureMinCondEntropy (k : ℕ) (R : ℝ) :=
  if h : 2 ≤ k then (Ico 1 k).inf' ⟨1, mem_Ico.mpr ⟨le_rfl, h⟩⟩
    (fun m => pureSubsetCondEntropy k m R) else 0

def pureUniformMI (k : ℕ) (R : ℝ) :=
  if 0 < k then (Real.log k) - pureMinCondEntropy k R else 0

private lemma pureMin_le (hm : 1 ≤ m) (hmk : m < k) :
    pureMinCondEntropy k R ≤ pureSubsetCondEntropy k m R := by
  rw [pureMinCondEntropy, dif_pos (show 2 ≤ k by omega)]
  exact inf'_le _ (mem_Ico.mpr ⟨hm,hmk⟩)

private lemma tier_mass (hR : 1 < R) (hr : IsTwoTier R r) :
    (∑ i, r i) * pureMinCondEntropy k R ≤ entropyMass r := by
  classical
  obtain ⟨c,hc,⟨i,hi⟩,⟨j,hj⟩,levels⟩ := hr
  let s := univ.filter (fun t => r t = R * c)
  have mem (t) : t ∈ s ↔ r t = R * c := by simp [s]
  have hm := card_pos.mpr (show s.Nonempty from ⟨j, (mem j).mpr hj⟩)
  have hmk : s.card < k := by
    apply lt_of_lt_of_eq _ (show (univ : Finset (Fin k)).card = k by simp)
    exact card_lt_card ⟨subset_univ _, fun h => (mul_lt_mul_of_pos_right hR hc).ne
      (by rw [one_mul, ← (mem i).mp (h (mem_univ i)), hi])⟩
  let w := fun t => if t ∈ s then R else (1 : ℝ)
  have eq : r = fun t => c * w t := by
    ext t
    unfold w
    split
    · rw [(mem t).mp ‹_›, mul_comm]
    · rw [mul_one]
      exact (levels t).resolve_right (mt (mem t).mpr ‹_›)
  let D := (s.card : ℝ) * R + ((k : ℝ) - (s.card : ℝ))
  have pos : 0 < R := by linarith
  have hd : 0 < D := add_pos (mul_pos (Nat.cast_pos.mpr hm) pos)
    (sub_pos.mpr (Nat.cast_lt.mpr hmk))
  have sw : ∑ t, w t = D := by
    have e (t) : w t = (if t ∈ s then R-1 else 0) + 1 := by unfold w; split <;> ring
    simp_rw [e]
    rw [sum_add_distrib, ← sum_filter]
    simp [D]
    ring
  have se : ∑ t, Real.negMulLog (w t) = -((s.card : ℝ) * R * Real.log R) := by
    simp only [w, apply_ite Real.negMulLog, Real.negMulLog_one]
    rw [← sum_filter]
    simp [Real.negMulLog_def]
    ring
  rw [eq, entropy_scale, ← mul_sum, sw, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_trans (mul_le_mul_of_nonneg_left (pureMin_le hm hmk) hd.le)
  unfold entropyMass
  rw [se, sw]
  change D * tierEntropy R s.card ((k : ℝ) - s.card) ≤ _
  dsimp [tierEntropy, ratio, Real.negMulLog_def]
  rw [if_pos (And.intro hd pos), if_pos hd]
  change D * (Real.log D - _ / D) ≤ _
  rw [mul_sub, mul_div_cancel₀ _ hd.ne']
  linarith

theorem uniform_pure_shannon_capacity_bound (hk : 2 ≤ k) (hR : 1 < R) (hw : IsPureLDP R W) :
    pureMinCondEntropy k R ≤ condEntropy (uniformPrior k) W := by
  have pos : 0 < k := by omega
  obtain ⟨n,V,hv,tiers,dom⟩ := pure_ldp_two_tier_reduction hk hR
    (shannon_utility (uniform_prior pos)) hw
  rw [cond_util, cond_util, neg_le_neg_iff] at dom
  apply le_trans _ dom
  rw [uniform_cond pos, one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (by exact_mod_cast pos : 0 < (k : ℝ))).mpr
  have h := sum_le_sum (s := univ) (fun y _ => tier_mass hR (tiers y))
  rw [← sum_mul, sum_comm] at h
  simpa [hv.1.2, mul_comm] using h


private lemma tangent {C x y : ℝ} (hc : 0 ≤ C) (hx : 0 < x) (hy : 0 < y) :
    Real.log y - C / y ≤ Real.log x - C / x + (y-x) * (x+C) / x ^ 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have e : y / x - 1 - C / y + C / x - (y-x) * (x+C) / x ^ 2 =
      -(C * (y-x)^2) / y / x ^ 2 := by field_simp; ring
  have neg := div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hc (sq_nonneg (y-x)))) hy.le)
    (sq_nonneg x)
  linarith

private lemma logChord {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z-y) * Real.log x + (y-x) * Real.log z ≤ (z-x) * Real.log y := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have l := tangent (C := 0) le_rfl hy hx
  have r := tangent (C := 0) le_rfl hy hz
  simp only [zero_div, sub_zero, add_zero] at l r
  linear_combination (z-y) * l + (y-x) * r

private lemma logScale {x K : ℝ} (hx : 1 ≤ x) (hk : x ≤ K) :
    (x-1) * Real.log K ≤ (K-1) * Real.log x := by
  simpa using logChord zero_lt_one hx hk

private lemma tierFormula {A B : ℝ} (hR : 0 < R) (hd : 0 < A * R + B) :
    tierEntropy R A B = Real.log (A * R + B) - (A * R * Real.log R) / (A * R + B) := by
  simp [tierEntropy, ratio, hR, hd]

private lemma tierZero {A : ℝ} (ha : 0 < A) (hr : 0 < R) :
    tierEntropy R A 0 = Real.log A := by
  rw [tierFormula hr (by positivity), add_zero, Real.log_mul ha.ne' hr.ne',
    mul_div_cancel_left₀ _ (mul_pos ha hr).ne']
  ring

private lemma tierChord {A B Z : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hz : 0 ≤ Z) (hr : 1 ≤ R) :
    Z * Real.log A + B * tierEntropy R A (B+Z) ≤ (B+Z) * tierEntropy R A B := by
  have pos : 0 < R := by linarith
  have h := mul_nonneg (mul_pos ha pos).le (Real.log_nonneg hr)
  have x := mul_pos ha pos
  have y := add_pos_of_pos_of_nonneg x hb
  have z := add_pos_of_pos_of_nonneg x (add_nonneg hb hz)
  rw [← tierZero ha pos, tierFormula pos (by positivity), add_zero, tierFormula pos z,
    tierFormula pos y]
  linear_combination Z * tangent h y x + B * tangent h y z

private lemma min_log (hk : 2 ≤ k) (hr : 1 ≤ R) : pureMinCondEntropy k R ≤ Real.log k := by
  rcases hr.eq_or_lt with rfl | hr
  · apply (pureMin_le (R := 1) (by decide : 1 ≤ 1) hk).trans
    have pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    simp [pureSubsetCondEntropy, tierEntropy, ratio, pos]
  · let U := fun (_ : Fin k) (_ : Fin 1) => (1 : ℝ)
    have hu : IsPureLDP R U := by
      exact ⟨by simp [IsChannel,U], by simp [pairDefect,U, sub_nonpos.mpr hr.le]⟩
    apply (uniform_pure_shannon_capacity_bound hk hr hu).trans
    have h := uniform_prior (k := k) (by omega)
    have e := uniform_entropy (k := k) (by omega)
    simpa [U, condEntropy, colMass, h.2, priorEntropy] using e.le

private lemma interpolate {A B Z K H : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hz : 0 ≤ Z) (eq : A+B+Z = K) (hk : 1 < K) (hr : 1 ≤ R)
    (hm : H ≤ Real.log K) (he : A < K → H ≤ tierEntropy R A (K-A)) :
    (1 - ratio Z (K-1)) * H ≤ tierEntropy R A B := by
  have pos := sub_pos.mpr hk
  have ap : 0 < A := by linarith
  by_cases lt : A < K
  · have l := (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha)).trans
      (logScale ha lt.le)
    have r := he lt
    rw [show K-A = B+Z by linarith] at r
    rw [ratio, if_pos pos, sub_div' pos.ne', div_mul_eq_mul_div]
    apply (div_le_iff₀ pos).mpr
    apply le_of_mul_le_mul_left _ (show 0 < B+Z by linarith)
    subst K
    linear_combination Z * l + B * (A+B+Z-1) * r +
      (A+B+Z-1) * tierChord ap hb hz hr
  have bz : B = 0 := by linarith
  have zz : Z = 0 := by linarith
  rw [bz, tierZero ap (by linarith), zz, ratio, if_pos pos, zero_div, sub_zero, one_mul,
    show A = K by linarith]
  exact hm

theorem two_tier_plus_zeros_never_beats_reveal_mixture (hk : 2 ≤ k) (hr : 1 ≤ R)
    {a b z : ℕ} (ha : 1 ≤ a) (eq : a+b+z = k) :
    (1 - ratio z ((k : ℝ)-1)) * pureMinCondEntropy k R ≤ tierEntropy R a b := by
  apply interpolate (by exact_mod_cast ha) (Nat.cast_nonneg b) (Nat.cast_nonneg z)
    (by exact_mod_cast eq) (by exact_mod_cast (show 1 < k from hk)) hr (min_log hk hr)
  intro h
  exact pureMin_le ha (by exact_mod_cast h)


private def cost (x : Fin k → ℝ) := ∑ i, ∑ j, max 0 (x i - 1 * x j)

private lemma flat_mass (hn : r ≠ 0) (hp : ∀ i, 0 ≤ r i) (h : RatioConnected 1 r) :
    ((k-1 : ℝ) * (∑ i, r i) - cost r) * Real.log k ≤ (k-1 : ℝ) * entropyMass r := by
  classical
  obtain ⟨z,hz⟩ := posEntry hn hp
  let s := univ.filter (fun i => 0 < r i)
  have mem (i) : i ∈ s ↔ 0 < r i := by simp [s]
  have hs : 1 ≤ (s.card : ℝ) := by
    exact_mod_cast (show 1 ≤ s.card from card_pos.mpr ⟨z,(mem z).mpr hz⟩)
  have le : (s.card : ℝ) ≤ k := by exact_mod_cast (show s.card ≤ k by simpa using card_le_univ s)
  have e (i) : r i = if i ∈ s then r z else 0 := by
    split
    · refine h (fun j => r j = r z) ?_ z hz rfl i ((mem i).mp ‹_›)
      rintro a b _ _ (ed|ed) eq <;> linarith
    · exact le_antisymm (le_of_not_gt (mt (mem i).mpr ‹_›)) (hp i)
  have tot : ∑ i, r i = s.card * r z := by
    calc
      _ = ∑ i, if i ∈ s then r z else 0 := sum_congr rfl fun i _ => e i
      _ = _ := by rw [← sum_filter]; simp
  have ent : entropyMass r = s.card * r z * Real.log s.card := by
    have H : ∑ i, Real.negMulLog (r i) = s.card * Real.negMulLog (r z) := by
      calc
        _ = ∑ i, if i ∈ s then Real.negMulLog (r z) else 0 :=
          sum_congr rfl fun i _ => by rw [e i]; split <;> simp
        _ = _ := by rw [← sum_filter]; simp
    rw [entropyMass, H, tot, Real.negMulLog_mul, Real.negMulLog_def]
    ring
  have c : cost r = ((k : ℝ) - s.card) * (∑ i, r i) := by
    rw [cost, mul_sum]
    apply sum_congr rfl
    intro i _
    have pt (j) : max 0 (r i - 1 * r j) = r i - (if j ∈ s then r i else 0) := by
      by_cases hj : j ∈ s
      · rw [if_pos hj, sub_self]
        apply max_eq_left
        rw [one_mul, sub_nonpos, e j, if_pos hj, e i]
        split <;> first | exact le_rfl | exact hz.le
      rw [if_neg hj, e j, if_neg hj, mul_zero, sub_zero, max_eq_right (hp i)]
    simp_rw [pt]
    rw [sum_sub_distrib, ← sum_filter]
    simp [sub_mul]
  rw [c, tot, ent]
  have hscale := mul_le_mul_of_nonneg_left (logScale hs le)
    (mul_nonneg (Nat.cast_nonneg s.card) hz.le)
  linarith only [hscale]

private lemma column_delta (hk : 2 ≤ k) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ((k-1 : ℝ) * (∑ i, w i) - cost w) * Real.log k ≤ (k-1 : ℝ) * entropyMass w := by
  apply connectedInduction (R := 1) le_rfl _ _ _ _ w hw
  · simp [cost, entropyMass]
  · intro r hp hn h
    exact flat_mass hn hp h
  · intro u v hu hv add a b
    have c : cost (u+v) = cost u + cost v := by simp only [cost, add, sum_add_distrib]
    rw [c]
    simp only [Pi.add_apply, sum_add_distrib]
    have pos : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
    have h := mul_le_mul_of_nonneg_left (entropy_super hu hv) (sub_nonneg.mpr pos.le)
    linarith

theorem pure_delta_shannon_upper (hk : 2 ≤ k) (_hd : 0 ≤ δ) (_hd' : δ ≤ 1)
    (hw : IsApproxLDP 1 δ W) : mutualInfo (uniformPrior k) W ≤ δ * Real.log k := by
  have pos : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have budget (i) : ∑ j, pairDefect 1 W i j ≤ ((k : ℝ) - 1) * δ := by
    calc
      _ ≤ ∑ j, (δ - if j = i then δ else 0) := by
        apply sum_le_sum
        intro j _
        split
        · subst j; simp [pairDefect]
        rw [sub_zero]
        exact hw.2 i j (Ne.symm ‹_›)
      _ = _ := by rw [sum_sub_distrib]; simp [sub_mul]
  have costle : ∑ y, cost (fun i => W i y) ≤ (k : ℝ) * ((k - 1 : ℝ) * δ) := by
    unfold cost
    rw [sum_comm]
    have b := sum_le_sum (s := univ) (fun i _ => budget i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    exact le_trans (sum_le_sum (fun i _ => (sum_comm (f :=
      fun y j => max 0 (W i y - 1 * W j y))).le)) b
  have h := sum_le_sum (s := univ) fun y _ => column_delta hk (fun i => W i y) (fun i => hw.1.1 i y)
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm (f := fun y i => W i y)] at h
  simp only [hw.1.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [mutualInfo, uniform_entropy (by omega), uniform_cond (by omega), one_div, inv_mul_eq_div,
    sub_le_comm, le_div_iff₀ (by linarith : 0 < (k : ℝ))]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr pos)
  linarith only [h, mul_le_mul_of_nonneg_right costle (Real.log_nonneg pos.le)]

theorem pure_delta_shannon_attained (hk : 2 ≤ k) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ∃ (m : ℕ) (W : Fin k → Fin m → ℝ), IsApproxLDP 1 δ W ∧
      mutualInfo (uniformPrior k) W = δ * Real.log k := by
  let U := fun (_ : Fin k) (_ : Fin 1) => (1 : ℝ)
  have hu : IsPureLDP 1 U := by simp [IsPureLDP, IsApproxLDP, IsChannel, pairDefect, U]
  have hr := reveal_ldp (k := k) (R := 1) le_rfl
  have hc := mix_ldp hd (sub_nonneg.mpr hd') (by ring) hr hu
  rw [mul_one, mul_zero, add_zero] at hc
  have hp := uniform_prior (k := k) (by omega)
  have he := uniform_entropy (k := k) (by omega)
  have eq : condEntropy (uniformPrior k) U = Real.log k := by
    simpa [U, condEntropy, colMass, hp.2, priorEntropy] using he
  refine ⟨_,_,hc,?_⟩
  rw [mutualInfo, he, mix_cond hd (sub_nonneg.mpr hd') hp hr.1 hu.1, reveal_cond, eq]
  ring


def binary (x y : ℝ) (i : Fin 2) := if i = 0 then x else y

def binaryPure (R : ℝ) (Ψ : (Fin 2 → ℝ) → ℝ) :=
  ratio (Ψ (binary R 1) + Ψ (binary 1 R)) (R + 1)

def binaryReveal (Ψ : (Fin 2 → ℝ) → ℝ) := Ψ (binary 1 0) + Ψ (binary 0 1)

private lemma binary_dual (hR : 1 ≤ R) {Ψ : (Fin 2 → ℝ) → ℝ} (h : IsUtility Ψ) :
    ∃ x y : ℝ, x ≤ Ψ (binary 1 0) ∧ y ≤ Ψ (binary 0 1) ∧
      R*x+y = Ψ (binary R 1) ∧ x+R*y = Ψ (binary 1 R) := by
  have pos : 0 < R := by linarith
  rcases hR.eq_or_lt with rfl | lt
  · have u := h.2 (binary 1 0) (binary 0 1) (fun _ => ite_nonneg zero_le_one le_rfl)
      (fun _ => ite_nonneg le_rfl zero_le_one)
    rw [show binary 1 0 + binary 0 1 = binary 1 1 by ext i; simp [binary]; split <;> simp] at u
    exact ⟨_, Ψ (binary 1 1) - Ψ (binary 1 0), le_rfl, by linarith, by ring, by ring⟩
  have den : 0 < R^2 - 1 := by nlinarith
  have p (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i) : 0 ≤ binary a b i := ite_nonneg ha hb
  have a := h.2 (binary 1 R) ((R^2-1) • binary 1 0) (p _ _ zero_le_one pos.le)
    (fun i => mul_nonneg den.le (p _ _ zero_le_one le_rfl i))
  have b := h.2 (binary R 1) ((R^2-1) • binary 0 1) (p _ _ pos.le zero_le_one)
    (fun i => mul_nonneg den.le (p _ _ le_rfl zero_le_one i))
  rw [show binary 1 R + (R^2-1) • binary 1 0 = R • binary R 1 by
        ext i; simp [binary]; split <;> ring,
      h.1 _ den.le _ (p _ _ zero_le_one le_rfl), h.1 _ pos.le _ (p _ _ pos.le zero_le_one)] at a
  rw [show binary R 1 + (R^2-1) • binary 0 1 = R • binary 1 R by
        ext i; simp [binary]; split <;> ring,
      h.1 _ den.le _ (p _ _ le_rfl zero_le_one), h.1 _ pos.le _ (p _ _ zero_le_one pos.le)] at b
  refine ⟨(R * Ψ (binary R 1) - Ψ (binary 1 R)) / (R^2 - 1),
    (R * Ψ (binary 1 R) - Ψ (binary R 1)) / (R^2 - 1),
    (div_le_iff₀ den).mpr (by linarith), (div_le_iff₀ den).mpr (by linarith), ?_, ?_⟩
  all_goals field_simp; ring

private lemma binary_col (hR : 1 ≤ R) {Ψ : (Fin 2 → ℝ) → ℝ} (h : IsUtility Ψ)
    {x y : ℝ} (hx : R*x+y = Ψ (binary R 1)) (hy : x+R*y = Ψ (binary 1 R))
    (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Ψ w ≤ x * w 0 + y * w 1 +
      (Ψ (binary 1 0) - x) * max 0 (w 0 - R * w 1) +
      (Ψ (binary 0 1) - y) * max 0 (w 1 - R * w 0) := by
  have pos : 0 < R := by linarith
  have p (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i) : 0 ≤ binary a b i := ite_nonneg ha hb
  apply connectedInduction hR _ _ _ _ w hw
  · have hz := h.1 0 le_rfl 0 (fun _ => le_rfl)
    simp at hz
    simp [hz]
  · intro r hp _ conn
    by_cases h0 : 0 < r 0
    · by_cases h1 : 0 < r 1
      · have ed : RatioEdge R r 0 1 := by
          by_contra ne
          apply (show (1 : Fin 2) ≠ 0 by decide)
          refine conn (fun i => i = 0) ?_ 0 h0 rfl 1 h1
          rintro i j _ _ e rfl
          fin_cases j
          · rfl
          · exact False.elim (ne e)
        rcases ed with e | e
        · have eq : r = r 1 • binary R 1 := by
            ext i; fin_cases i <;> simp [binary, e, mul_comm]
          rw [max_eq_left (by linarith : r 0 - R * r 1 ≤ 0),
            max_eq_left (by nlinarith [hp 0, le_mul_of_one_le_left h1.le hR] :
              r 1 - R * r 0 ≤ 0)]
          conv_lhs => rw [eq, h.1 _ h1.le _ (p _ _ pos.le zero_le_one), ← hx]
          rw [e]; exact le_of_eq (by ring)
        · have eq : r = r 0 • binary 1 R := by
            ext i; fin_cases i <;> simp [binary, e, mul_comm]
          rw [max_eq_left (by nlinarith [hp 1, le_mul_of_one_le_left h0.le hR] :
              r 0 - R * r 1 ≤ 0), max_eq_left (by linarith : r 1 - R * r 0 ≤ 0)]
          conv_lhs => rw [eq, h.1 _ h0.le _ (p _ _ zero_le_one pos.le), ← hy]
          rw [e]; exact le_of_eq (by ring)
      have e := le_antisymm (le_of_not_gt h1) (hp 1)
      have eq : r = r 0 • binary 1 0 := by ext i; fin_cases i <;> simp [binary, e]
      conv_lhs => rw [eq, h.1 _ h0.le _ (p _ _ zero_le_one le_rfl)]
      rw [e, mul_zero R, sub_zero, max_eq_right h0.le,
        max_eq_left (sub_nonpos.mpr (mul_nonneg pos.le h0.le))]
      exact le_of_eq (by ring)
    have e := le_antisymm (le_of_not_gt h0) (hp 0)
    have eq : r = r 1 • binary 0 1 := by ext i; fin_cases i <;> simp [binary, e]
    conv_lhs => rw [eq, h.1 _ (hp 1) _ (p _ _ le_rfl zero_le_one)]
    rw [e, mul_zero R, sub_zero, max_eq_right (hp 1),
      max_eq_left (sub_nonpos.mpr (mul_nonneg pos.le (hp 1)))]
    exact le_of_eq (by ring)
  · intro u v hu hv add a b
    rw [add, add, Pi.add_apply, Pi.add_apply]
    linarith only [a,b,h.2 u v hu hv]

theorem binary_k2_reveal_mixture_upper (hR : 1 ≤ R) (_hd : 0 ≤ δ) (_hd' : δ ≤ 1)
    {Ψ : (Fin 2 → ℝ) → ℝ} (h : IsUtility Ψ) {W : Fin 2 → Fin m → ℝ}
    (hw : IsApproxLDP R δ W) :
    utility Ψ W ≤ (1-δ) * binaryPure R Ψ + δ * binaryReveal Ψ := by
  obtain ⟨x,y,l,r,hx,hy⟩ := binary_dual hR h
  have val : binaryPure R Ψ = x + y := by
    have den : 0 < R + 1 := by linarith
    rw [binaryPure, ratio, if_pos den, ← hx, ← hy]
    exact (div_eq_iff den.ne').mpr (by ring)
  have s := sum_le_sum (s := univ) (fun t _ => binary_col hR h hx hy
    (fun i => W i t) (fun i => hw.1.1 i t))
  simp only [sum_add_distrib, ← mul_sum, hw.1.2] at s
  rw [utility, val, binaryReveal]
  have u := mul_le_mul_of_nonneg_left (hw.2 0 1 (by decide)) (sub_nonneg.mpr l)
  have v := mul_le_mul_of_nonneg_left (hw.2 1 0 (by decide)) (sub_nonneg.mpr r)
  unfold pairDefect at u v
  linarith only [s,u,v]


private lemma log_interval {x t : ℝ} (ht : |t| < 1)
    (e : (1+t) / (1-t) = x) :
    let p := ∑ i ∈ range 8, t ^ (2*i+1) / (2*(i:ℝ)+1)
    let d := |t|^17 / (1-t^2)
    2*(p+ -d) ≤ Real.log x ∧ Real.log x ≤ 2*(p+d) := by
  have _h1 : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
  have _h2 : 0 < 1-t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have h := Real.sum_range_sub_log_div_le ht 8
  rw [e, abs_le] at h
  dsimp
  constructor <;> linarith

private lemma log2_range :
    0.693147 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693148 := by
  have h := log_interval (x := 2) (t := 1/3) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma log_shift {x t : ℝ} (n : ℕ) (hx : 0 < x)
    (ht : |t| < 1) (e : (1+t) / (1-t) = x / 2^n) :
    let p := ∑ i ∈ range 8, t ^ (2*i+1) / (2*(i:ℝ)+1)
    let d := |t|^17 / (1-t^2)
    (n:ℝ)*0.693147 + 2*(p+ -d) ≤ Real.log x ∧ Real.log x ≤ (n:ℝ)*0.693148 + 2*(p+d) := by
  have _h1 : 0 < 1-t := by linarith [(abs_lt.mp ht).2]
  have _h2 : 0 < 1-t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have h := log_interval ht e
  rw [Real.log_div hx.ne' (by positivity), Real.log_pow] at h
  have a := mul_le_mul_of_nonneg_left log2_range.1 (Nat.cast_nonneg (α := ℝ) n)
  have b := mul_le_mul_of_nonneg_left log2_range.2 (Nat.cast_nonneg (α := ℝ) n)
  dsimp at h ⊢
  constructor <;> linarith


private lemma ln34 : 3.52635 ≤ Real.log 34 ∧ Real.log 34 ≤ 3.52638 := by
  have h := log_shift (x := 34) (t := 2/66) 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln97 : 4.5747 ≤ Real.log 97 ∧ Real.log 97 ≤ 4.57473 := by
  have h := log_shift (x := 97) (t := 33/161) 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln169 : 5.12988 ≤ Real.log 169 ∧ Real.log 169 ≤ 5.12991 := by
  have h := log_shift (x := 169) (t := 41/297) 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith


private lemma ln8 : 2.07943 ≤ Real.log 8 ∧ Real.log 8 ≤ 2.07946 := by
  have h := log_shift (x := 8) (t := 0/16) 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln16 : 2.77257 ≤ Real.log 16 ∧ Real.log 16 ≤ 2.7726 := by
  have h := log_shift (x := 16) (t := 0/32) 4 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln10 : 2.30257 ≤ Real.log 10 ∧ Real.log 10 ≤ 2.3026 := by
  have h := log_shift (x := 10) (t := 2/18) 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln80 : 4.38201 ≤ Real.log 80 ∧ Real.log 80 ≤ 4.38204 := by
  have h := log_shift (x := 80) (t := 16/144) 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln160 : 5.07516 ≤ Real.log 160 ∧ Real.log 160 ≤ 5.07519 := by
  have h := log_shift (x := 160) (t := 32/288) 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln100 : 4.60516 ≤ Real.log 100 ∧ Real.log 100 ≤ 4.60519 := by
  have h := log_shift (x := 100) (t := 36/164) 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln25 : 3.21886 ≤ Real.log 25 ∧ Real.log 25 ≤ 3.21889 := by
  have h := log_shift (x := 25) (t := 9/41) 4 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln106 : 4.66342 ≤ Real.log 106 ∧ Real.log 106 ≤ 4.66345 := by
  have h := log_shift (x := 106) (t := 42/170) 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln178 : 5.18177 ≤ Real.log 178 ∧ Real.log 178 ≤ 5.1818 := by
  have h := log_shift (x := 178) (t := 50/306) 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln241 : 5.48478 ≤ Real.log 241 ∧ Real.log 241 ≤ 5.48481 := by
  have h := log_shift (x := 241) (t := 113/369) 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln268 : 5.59097 ≤ Real.log 268 ∧ Real.log 268 ≤ 5.591 := by
  have h := log_shift (x := 268) (t := 12/524) 8 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln196 : 5.2781 ≤ Real.log 196 ∧ Real.log 196 ≤ 5.27813 := by
  have h := log_shift (x := 196) (t := 68/324) 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private def tri (x y z : ℝ) :=
  Real.negMulLog x + Real.negMulLog (8*y) + Real.negMulLog (16*z) -
    Real.negMulLog (x+8*y+16*z)

private def T := (tri 10 1 1 + tri 1 10 1 + tri 1 1 10) / 12
private def d0 := (tri 10 1 1 - T) / 9
private def d1 := (tri 1 10 1 - T) / 9
private def d2 := (tri 1 1 10 - T) / 9

private lemma tri_const : T ≤ tri 1 1 1 := by
  norm_num [T, tri, Real.negMulLog_def]
  linarith only [ln8,ln16,ln25,ln10,ln80,ln160,ln34,ln97,ln169]

private lemma tri_double0 : d0 + 10*d1 + 10*d2 ≤ tri 1 10 10 := by
  norm_num [d0,d1,d2,T,tri,Real.negMulLog_def]
  linarith only [ln8,ln16,ln10,ln80,ln160,ln34,ln97,ln169,ln241]

private lemma tri_double1 : 10*d0 + d1 + 10*d2 ≤ tri 10 1 10 := by
  norm_num [d0,d1,d2,T,tri,Real.negMulLog_def]
  linarith only [ln8,ln16,ln10,ln80,ln160,ln34,ln97,ln169,ln178]

private lemma tri_double2 : 10*d0 + 10*d1 + d2 ≤ tri 10 10 1 := by
  norm_num [d0,d1,d2,T,tri,Real.negMulLog_def]
  linarith only [ln8,ln16,ln10,ln80,ln160,ln34,ln97,ln169,ln106]

private lemma tri_gap : tri 100 1 10 + tri 100 10 1 < 11 * tri 10 1 1 := by
  norm_num [tri,Real.negMulLog_def]
  linarith only [ln8,ln16,ln10,ln80,ln160,ln34,ln100,ln268,ln196]

private lemma tri_scale (c x y z : ℝ) :
    tri (c*x) (c*y) (c*z) = c * tri x y z := by
  unfold tri
  rw [mul_left_comm 8 c, mul_left_comm 16 c, ← mul_add, ← mul_add]
  simp only [Real.negMulLog_mul]
  ring

private lemma tri_dual (x y z : ℝ) (hx : x = 1 ∨ x = 10) (hy : y = 1 ∨ y = 10)
    (hz : z = 1 ∨ z = 10) : x*d0 + y*d1 + z*d2 ≤ tri x y z := by
  have sum : d0 + d1 + d2 = T := by unfold d0 d1 d2 T; ring
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
  · linarith only [sum,tri_const]
  · unfold d0 d1 d2 T; exact le_of_eq (by ring)
  · unfold d0 d1 d2 T; exact le_of_eq (by ring)
  · linarith only [tri_double0]
  · unfold d0 d1 d2 T; exact le_of_eq (by ring)
  · linarith only [tri_double1]
  · linarith only [tri_double2]
  · have e := tri_scale 10 1 1 1
    rw [mul_one] at e
    linarith only [e,sum,tri_const]

private lemma third (x y z : ℝ) : ![x,y,z] 2 = z := rfl

private def p3 : Fin 3 → ℝ := ![1/25,8/25,16/25]

private lemma prior3 : IsPrior p3 := by
  constructor
  · intro i; fin_cases i <;> norm_num [p3]
  · norm_num [p3, Fin.sum_univ_three, third]

private lemma cond3 (W : Fin 3 → Fin m → ℝ) :
    condEntropy p3 W = (∑ y, tri (W 0 y) (W 1 y) (W 2 y)) / 25 := by
  rw [sum_div]
  apply sum_congr rfl
  intro y _
  have h := entropy_scale (1/25) ![W 0 y,8*W 1 y,16*W 2 y]
  norm_num [entropyMass, Fin.sum_univ_three, third] at h
  norm_num [p3, tri, colMass, Fin.sum_univ_three, third]
  convert h using 1 <;> ring_nf

private lemma dual3 {W : Fin 3 → Fin m → ℝ} (hw : IsPureLDP 10 W) :
    T / 25 ≤ condEntropy p3 W := by
  obtain ⟨n,V,hv,tiers,dom⟩ := pure_ldp_two_tier_reduction (by decide : 2 ≤ 3)
    (by norm_num : (1 : ℝ) < 10) (shannon_utility prior3) hw
  rw [cond_util, cond_util, neg_le_neg_iff] at dom
  apply le_trans _ dom
  rw [cond3]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have col (y) : V 0 y * d0 + V 1 y * d1 + V 2 y * d2 ≤ tri (V 0 y) (V 1 y) (V 2 y) := by
    obtain ⟨c,hc,_,_,h⟩ := tiers y
    have split (i) : ∃ t : ℝ, (t = 1 ∨ t = 10) ∧ V i y = c * t := by
      rcases h i with a|a
      · exact ⟨1, Or.inl rfl, by simpa using a⟩
      · exact ⟨10, Or.inr rfl, by rw [mul_comm]; exact a⟩
    obtain ⟨a,ha,ea⟩ := split 0
    obtain ⟨b,hb,eb⟩ := split 1
    obtain ⟨d,hd,ed⟩ := split 2
    rw [ea,eb,ed,tri_scale]
    linarith only [mul_le_mul_of_nonneg_left (tri_dual a b d ha hb hd) hc.le]
  have s := sum_le_sum (s := univ) (fun y _ => col y)
  simp only [sum_add_distrib, ← sum_mul, hv.1.2, one_mul] at s
  exact le_trans (le_of_eq (by unfold d0 d1 d2 T; ring)) s


private lemma spread (hp : IsPrior π) (hr : 1 ≤ R) {H d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hw : IsPureLDP R W) (he : condEntropy π W = H)
    (hv : IsApproxLDP R d V) (gap : condEntropy π V < (1-d)*H)
    (lo : 0 < δ) (hi : δ < 1) :
    ∃ (l : ℕ) (U : Fin k → Fin l → ℝ), IsApproxLDP R δ U ∧ condEntropy π U < (1-δ)*H := by
  by_cases le : δ ≤ d
  · let t := δ / d
    have pt : 0 < t := div_pos lo hd
    have lt : t ≤ 1 := (div_le_one hd).mpr le
    have et : t * d = δ := div_mul_cancel₀ _ hd.ne'
    have h := mix_ldp pt.le (sub_nonneg.mpr lt) (by ring) hv hw
    rw [et, mul_zero, add_zero] at h
    refine ⟨_,_,h,?_⟩
    rw [mix_cond pt.le (sub_nonneg.mpr lt) hp hv.1 hw.1, he]
    linarith only [mul_lt_mul_of_pos_left gap pt, congrArg (· * H) et]
  · have den : 0 < 1-d := sub_pos.mpr hd'
    let t := (1-δ) / (1-d)
    have pt : 0 < t := div_pos (sub_pos.mpr hi) den
    have lt : t ≤ 1 := (div_le_one den).mpr (by linarith)
    have et : t * (1-d) = 1-δ := div_mul_cancel₀ _ den.ne'
    have hr' := reveal_ldp (k := k) hr
    have h := mix_ldp pt.le (sub_nonneg.mpr lt) (by ring) hv hr'
    rw [show t*d+(1-t)*1 = δ by linarith] at h
    refine ⟨_,_,h,?_⟩
    rw [mix_cond pt.le (sub_nonneg.mpr lt) hp hv.1 hr'.1, reveal_cond, mul_zero, add_zero,
      ← et, mul_assoc]
    exact mul_lt_mul_of_pos_left gap pt

private def rr3 (i j : Fin 3) : ℝ := if i = j then 10/12 else 1/12

private lemma rr3_pure : IsPureLDP 10 rr3 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j; unfold rr3; split <;> norm_num
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, rr3, Fin.ext_iff]
  intro i j _
  apply le_of_eq
  apply sum_eq_zero
  intro t _
  apply max_eq_left
  unfold rr3
  split_ifs <;> norm_num

private lemma rr3_value : condEntropy p3 rr3 = T / 25 := by
  rw [cond3, Fin.sum_univ_three]
  norm_num [rr3, Fin.ext_iff]
  have a := tri_scale (1/12) 10 1 1
  have b := tri_scale (1/12) 1 10 1
  have c := tri_scale (1/12) 1 1 10
  norm_num at a b c
  unfold T
  linarith

private def stairs3 (i : Fin 3) (y : Fin 7) : ℝ :=
  ![![1130,135,135,200,200,0,0], ![113,1350,135,2,20,180,0],
    ![113,135,1350,20,2,0,180]] i y / 1800

set_option maxHeartbeats 1500000 in
private lemma stairs3_ldp : IsApproxLDP 10 (1/10) stairs3 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i y; fin_cases i <;> fin_cases y <;> norm_num [stairs3]
  · intro i; fin_cases i <;> norm_num [stairs3,Fin.sum_univ_succ]
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) |
    norm_num [stairs3,pairDefect,Fin.sum_univ_succ,max_def]

private lemma stairs3_value : condEntropy p3 stairs3 < (1-1/10)*(T / 25) := by
  rw [cond3]
  have a := tri_scale (113/1800) 10 1 1
  have b := tri_scale (135/1800) 1 10 1
  have c := tri_scale (135/1800) 1 1 10
  have d := tri_scale (2/1800) 100 1 10
  have e := tri_scale (2/1800) 100 10 1
  have f : tri 0 (180/1800) 0 = 0 := by simp [tri]
  have g : tri 0 0 (180/1800) = 0 := by simp [tri]
  norm_num at a b c d e f g
  norm_num [stairs3, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  unfold T
  linarith only [a,b,c,d,e,f,g,tri_gap]

private def extendPrior (n : ℕ) : Fin (3+n) → ℝ := Fin.addCases p3 (fun _ => 0)

private lemma extend_valid (n : ℕ) : IsPrior (extendPrior n) := by
  constructor
  · intro i
    cases i using Fin.addCases with
    | left j => simpa [extendPrior] using prior3.1 j
    | right j => simp [extendPrior]
  · rw [Fin.sum_univ_add]
    simp [extendPrior, prior3.2]

private lemma restrict_cond (W : Fin (3+n) → Fin m → ℝ) :
    condEntropy (extendPrior n) W = condEntropy p3 (fun i => W (Fin.castAdd n i)) := by
  simp [condEntropy, colMass, Fin.sum_univ_add (a := 3) (b := n), extendPrior]

private lemma pre_ldp {l : ℕ} (f : Fin l → Fin k) (hR : 1 ≤ R) (hd : 0 ≤ δ)
    (hw : IsApproxLDP R δ W) : IsApproxLDP R δ (fun i => W (f i)) := by
  refine ⟨⟨fun i => hw.1.1 _,fun i => hw.1.2 _⟩, fun i j _ => ?_⟩
  by_cases e : f i = f j
  · apply le_trans _ hd
    apply le_of_eq
    apply sum_eq_zero
    intro y _
    simp only [e]
    exact max_eq_left (sub_nonpos.mpr (le_mul_of_one_le_left (hw.1.1 _ _) hR))
  exact hw.2 _ _ e

theorem nonuniform_shannon_reveal_mixture_fails_all_k_ge_3 (hk : 3 ≤ k)
    (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (π : Fin k → ℝ) (m : ℕ) (W : Fin k → Fin m → ℝ), IsPrior π ∧
      IsApproxLDP 10 δ W ∧ ∀ (n : ℕ) (V : Fin k → Fin n → ℝ), IsPureLDP 10 V →
        (1-δ) * mutualInfo π V + δ * priorEntropy π < mutualInfo π W := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨m,U,hu,h⟩ := spread prior3 (by norm_num : (1 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) < 1/10) (by norm_num) rr3_pure rr3_value stairs3_ldp stairs3_value hd hd'
  let f : Fin (3+n) → Fin 3 := Fin.addCases id (fun _ => 0)
  refine ⟨_,_,_,extend_valid n,pre_ldp f (by norm_num) hd.le hu,?_⟩
  intro l V hv
  have bound := dual3 (pre_ldp (Fin.castAdd n) (by norm_num) le_rfl hv)
  unfold mutualInfo
  rw [restrict_cond, restrict_cond]
  simp only [f,Fin.addCases_left,id_eq]
  linarith only [h, mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hd'.le)]


private lemma ln20 : 2.99572 ≤ Real.log 20 ∧ Real.log 20 ≤ 2.99575 := by
  have h := log_shift (x := 20) (t := 4/36) 4 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln29 : 3.36728 ≤ Real.log 29 ∧ Real.log 29 ≤ 3.36731 := by
  have h := log_shift (x := 29) (t := 13/45) 4 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln33 : 3.49649 ≤ Real.log 33 ∧ Real.log 33 ≤ 3.49652 := by
  have h := log_shift (x := 33) (t := 1/65) 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma ln48 : 3.87119 ≤ Real.log 48 ∧ Real.log 48 ≤ 3.87122 := by
  have h := log_shift (x := 48) (t := 16/80) 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at h
  constructor <;> linarith

private lemma rate_positive {K : ℝ} (h : 10 ≤ K) : 1 < K * (K-8) := by nlinarith

private lemma log_rate {K : ℝ} (h : 12 ≤ K) : Real.log (K*(K-8)) ≤ K / 3 := by
  have bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Real.log y - Real.log x ≤ y / x - 1 := by
    have e := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rwa [Real.log_div hy.ne' hx.ne'] at e
  have a := bound 12 K (by norm_num) (by linarith)
  have b := bound 4 (K-8) (by norm_num) (by linarith)
  have e := Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)
  norm_num at e
  rw [Real.log_mul (by linarith : K ≠ 0) (by linarith : K-8 ≠ 0)]
  linarith only [a,b,e,ln48]

private lemma rate_slope {K : ℝ} (hk : 11 ≤ K) (hr : R = K * (K-8))
    (casesK : K = 11 ∨ 12 ≤ K) :
    K * R * Real.log R ≤ (R-1) * (R+(K-1)) := by
  rcases casesK with rfl | h
  · norm_num at hr
    rw [hr]
    linarith only [ln33]
  have low : 1 < R := hr.symm ▸ rate_positive (by linarith)
  have big : K^2 / 3 ≤ R := by nlinarith
  have a := mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ R)
  have b := mul_le_mul_of_nonneg_left (show 2 ≤ K-1 by linarith)
    (by linarith : 0 ≤ R-1)
  have c := mul_le_mul_of_nonneg_left (show Real.log R ≤ K/3 by rw [hr]; exact log_rate h)
    (show 0 ≤ K*R by apply mul_nonneg <;> linarith)
  linarith

private lemma tier_compare {K A M : ℝ} (hr : 1 < R) (ha : 1 ≤ A) (hm : A ≤ M)
    (hk : M ≤ K) (hs : K * R * Real.log R ≤ (R-1) * (A*R+(K-A))) :
    tierEntropy R A (K-A) ≤ tierEntropy R M (K-M) := by
  have pos : 0 < R := by linarith
  have x : 0 < A*R+(K-A) := by nlinarith
  have y : 0 < M*R+(K-M) := by nlinarith
  rw [tierFormula pos x,tierFormula pos y]
  have h := Real.log_le_sub_one_of_pos (div_pos x y)
  rw [Real.log_div x.ne' y.ne'] at h
  apply le_of_sub_nonpos
  have q := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hm)
  calc
    _ ≤ (A*R+(K-A)) / (M*R+(K-M)) - 1 -
        A*R*Real.log R / (A*R+(K-A)) + M*R*Real.log R / (M*R+(K-M)) := by linarith
    _ ≤ 0 := by
      have y' : 0 < R*M+(K-M) := by rwa [mul_comm]
      field_simp [y']
      linarith only [q]

private lemma pure_one (hk : 10 ≤ k) (hr : R = (k : ℝ) * ((k : ℝ)-8)) :
    pureMinCondEntropy k R = tierEntropy R 1 ((k : ℝ)-1) := by
  have h : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have low : 1 < R := hr.symm ▸ rate_positive h
  apply le_antisymm
  · simpa [pureSubsetCondEntropy] using pureMin_le (R := R) (m := 1) le_rfl
      (show 1 < k by omega)
  rw [pureMinCondEntropy, dif_pos (show 2 ≤ k by omega)]
  apply le_inf'
  intro m hm
  obtain ⟨a,b⟩ := mem_Ico.mp hm
  have ma : 1 ≤ (m : ℝ) := by exact_mod_cast a
  have mb : (m : ℝ) ≤ k := by exact_mod_cast b.le
  unfold pureSubsetCondEntropy
  by_cases ten : k = 10
  · subst k
    norm_num at hr
    subst R
    by_cases one : m = 1
    · simp [one]
    have two : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    apply le_trans _ (tier_compare (R := 20) (by norm_num) (by norm_num : (1:ℝ) ≤ 2)
      two mb (by norm_num; linarith only [ln20]))
    norm_num [tierEntropy,ratio]
    linarith only [ln20,ln29,ln48]
  apply tier_compare low le_rfl ma mb
  rw [one_mul]
  apply rate_slope (by exact_mod_cast (show 11 ≤ k by omega)) hr
  rcases (show k = 11 ∨ 12 ≤ k by omega) with a|a
  · left; exact_mod_cast a
  · right; exact_mod_cast a


private lemma log_bounds {x y : ℝ} (hx : 0 < x) (le : x ≤ y) :
    2*(y-x) / (y+x) ≤ Real.log (y / x) ∧
    Real.log (y / x) ≤ (y-x)*(y+x) / (2*x*y) := by
  have hy : 0 < y := hx.trans_le le
  have h : 0 < y+x := by positivity
  have _h2 : 0 < 2*x*y := by positivity
  let t := (y-x) / (y+x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr le) h.le
  have lt : t < 1 := (div_lt_one h).mpr (by linarith)
  have eq : (1+t) / (1-t) = y / x := by
    have pos : 0 < 1-t := by linarith
    rw [div_eq_div_iff pos.ne' hx.ne']
    unfold t
    field_simp
    ring
  have l := Real.sum_range_le_log_div ht lt 1
  have u := Real.log_div_le_sum_range_add ht lt 0
  rw [eq] at l u
  norm_num at l u
  have den : 0 < 1-t^2 := by nlinarith
  have e : 2*t / (1-t^2) = (y-x)*(y+x) / (2*x*y) := by
    rw [div_eq_div_iff den.ne' _h2.ne']
    unfold t
    field_simp
    ring
  constructor
  · rw [mul_div_assoc]
    exact (by linarith only [l] : 2*t ≤ Real.log (y / x))
  rw [← e, mul_div_assoc]
  linarith

private def S3 (K R : ℝ) := R^2 + (K-2)*R + 1

private def gain (K R : ℝ) :=
  let S := S3 K R
  let D := R+(K-1)
  if 0 < R ∧ 0 < S ∧ 0 < D then
    S * Real.log (ratio (R*D) S) - ratio (R*(R-1)) (K-1) * Real.log (ratio D R) - Real.log R
  else 0

private lemma gain_large {K : ℝ} (hk : 13 ≤ K) (hr : R = K * (K-8)) :
    0 < gain K R := by
  let S := S3 K R
  let N := K-1
  have hR : 1 < R := hr.symm ▸ rate_positive (by linarith)
  have pos : 0 < R := by linarith
  have hn : 0 < N := by unfold N; linarith
  have hs : R^2 < S := by unfold S S3; nlinarith
  have sp : 0 < S := by linarith [sq_nonneg R]
  have dp : 0 < R+N := by positivity
  have rel : R*(R+N) = S + (R-1) := by unfold S S3 N; ring
  have l := (log_bounds sp (show S ≤ R*(R+N) by linarith)).1
  have u := (log_bounds pos (show R ≤ R+N by linarith)).2
  have a : R-1-1/2 ≤ S * Real.log (R*(R+N) / S) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left l sp.le)
    rw [rel, ← mul_div_assoc]
    apply (le_div_iff₀ (by linarith : 0 < S+(R-1)+S)).mpr
    nlinarith
  have b : R*(R-1) / N * Real.log ((R+N) / R) ≤
      R-1 - (R-1)*N / (2*(R+N)) := by
    apply le_trans (mul_le_mul_of_nonneg_left u (div_nonneg
      (mul_nonneg pos.le (sub_nonneg.mpr hR.le)) hn.le))
    have den : 0 < 2*(R+N) := by positivity
    exact le_of_eq (by field_simp; ring)
  have c : K/3 + 1/2 < (R-1)*N / (2*(R+N)) := by
    have den : 0 < 2*(R+N) := by positivity
    apply (lt_div_iff₀ den).mpr
    unfold N
    rw [hr]
    have x : 0 ≤ K-13 := by linarith
    linarith only [x,sq_nonneg (K-13),pow_nonneg x 3]
  have d : Real.log R ≤ K/3 := by rw [hr]; exact log_rate (by linarith)
  dsimp only [gain]
  rw [if_pos (show 0 < R ∧ 0 < S ∧ 0 < R+N from ⟨pos,sp,dp⟩)]
  change 0 < S * Real.log (ratio (R*(R+N)) S) - ratio (R*(R-1)) N *
    Real.log (ratio (R+N) R) - Real.log R
  simp only [ratio, if_pos sp, if_pos hn, if_pos pos]
  linarith only [a,b,c,d]


private lemma gain10 : 0 < gain 10 20 := by
  have a := (log_interval (x := 580/561) (t := 19/1141) (by norm_num) (by norm_num)).1
  have b := (log_interval (x := 29/20) (t := 9/49) (by norm_num) (by norm_num)).2
  norm_num [gain, S3, ratio, sum_range_succ] at a b ⊢
  linarith only [a,b,ln20]

private lemma gain11 : 0 < gain 11 33 := by
  have a := (log_interval (x := 1419/1387) (t := 32/2806) (by norm_num) (by norm_num)).1
  have b := (log_interval (x := 43/33) (t := 10/76) (by norm_num) (by norm_num)).2
  norm_num [gain, S3, ratio, sum_range_succ] at a b ⊢
  linarith only [a,b,ln33]

private lemma gain12 : 0 < gain 12 48 := by
  have a := (log_interval (x := 2832/2785) (t := 47/5617) (by norm_num) (by norm_num)).1
  have b := (log_interval (x := 59/48) (t := 11/107) (by norm_num) (by norm_num)).2
  norm_num [gain, S3, ratio, sum_range_succ] at a b ⊢
  linarith only [a,b,ln48]

private lemma gain_all (hk : 10 ≤ k) (hr : R = (k : ℝ) * ((k : ℝ)-8)) :
    0 < gain k R := by
  rcases (show k=10 ∨ k=11 ∨ k=12 ∨ 13 ≤ k by omega) with rfl|rfl|rfl|big
  · rw [hr]; norm_num; exact gain10
  · rw [hr]; norm_num; exact gain11
  · rw [hr]; norm_num; exact gain12
  exact gain_large (by exact_mod_cast big) hr

private def defect3 (K R : ℝ) := ratio (R*(R-1)) ((K-1)*S3 K R)

private def entropy3 (K R : ℝ) :=
  if 0 < R ∧ 0 < S3 K R then
    Real.log (S3 K R) - ratio ((2*R^2+(K-2)*R)*Real.log R) (S3 K R)
  else 0

private lemma S_pos {K : ℝ} (hk : 10 ≤ K) (hr : 1 < R) : 0 < S3 K R := by
  unfold S3
  nlinarith

private lemma defect3_range {K : ℝ} (hk : 10 ≤ K) (hr : 1 < R) :
    0 < defect3 K R ∧ defect3 K R < 1 := by
  have sp := S_pos hk hr
  have hn : 0 < K-1 := by linarith
  have den : 0 < (K-1)*S3 K R := mul_pos hn sp
  rw [defect3, ratio, if_pos den]
  refine ⟨div_pos (mul_pos (by linarith) (sub_pos.mpr hr)) den, (div_lt_one den).mpr ?_⟩
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left sp.le (by linarith : 1 ≤ K-1))
  unfold S3
  nlinarith

private lemma entropy3_gap {K : ℝ} (hk : 10 ≤ K) (hr : 1 < R) (hg : 0 < gain K R) :
    entropy3 K R < (1-defect3 K R)*tierEntropy R 1 (K-1) := by
  have sp := S_pos hk hr
  have hn : 0 < K-1 := by linarith
  have den : 0 < (K-1)*S3 K R := mul_pos hn sp
  have pos : 0 < R := by linarith
  have dp : 0 < R+(K-1) := by linarith
  have eq : gain K R = S3 K R *
      ((1-defect3 K R)*tierEntropy R 1 (K-1) - entropy3 K R) := by
    rw [tierFormula pos (by linarith : 0 < 1*R+(K-1)), one_mul]
    simp only [gain, defect3, entropy3, ratio, if_pos den, if_pos pos, if_pos hn, if_pos sp,
      if_pos (And.intro pos (And.intro sp dp)), if_pos (And.intro pos sp)]
    rw [Real.log_div (mul_pos pos dp).ne' sp.ne', Real.log_mul pos.ne' dp.ne',
      Real.log_div dp.ne' pos.ne']
    field_simp
    unfold S3
    ring
  rw [eq] at hg
  exact sub_pos.mp (pos_of_mul_pos_right hg sp.le)


private lemma buildUniform {ι : Type} [Fintype ι] (hk : 0 < k)
    (w : ι → Fin k → ℝ) {D H : ℝ} (hd : 0 < D)
    (nn : ∀ t i, 0 ≤ w t i) (row : ∀ i, ∑ t, w t i = D)
    (privacy : ∀ i j, i ≠ j → ∑ t, max 0 (w t i - R * w t j) ≤ D * δ)
    (ent : ∑ t, entropyMass (w t) = k * D * H) :
    ∃ m, ∃ W : Fin k → Fin m → ℝ, IsApproxLDP R δ W ∧
      condEntropy (uniformPrior k) W = H := by
  let e := (Fintype.equivFin ι).symm
  let W := fun i y => (1 / D) * w (e y) i
  have reindex (f : ι → ℝ) : ∑ y, f (e y) = ∑ t, f t :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have scale : 0 < 1 / D := by positivity
  refine ⟨_,W,⟨⟨fun i y => mul_nonneg scale.le (nn _ _), ?_⟩, ?_⟩, ?_⟩
  · intro i
    unfold W
    rw [← mul_sum, reindex (fun t => w t i), row, one_div_mul_cancel hd.ne']
  · intro i j ne
    calc
      pairDefect R W i j = 1 / D * ∑ t, max 0 (w t i - R * w t j) := by
        unfold pairDefect W
        rw [← reindex (fun t => max 0 (w t i - R * w t j)), mul_sum]
        apply sum_congr rfl
        intro y _
        rw [mul_max_of_nonneg _ _ scale.le, mul_zero, mul_sub, mul_left_comm R]
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_left (privacy i j ne) scale.le)
        rw [← mul_assoc, one_div_mul_cancel hd.ne', one_mul]
  · have kp : 0 < (k : ℝ) := by exact_mod_cast hk
    rw [uniform_cond hk]
    unfold W
    simp_rw [entropy_scale]
    rw [← mul_sum, reindex (fun t => entropyMass (w t)), ent]
    field_simp

private lemma one_spike (a : Fin k) (x y : ℝ) :
    ∑ i, (if i = a then x else y) = x + ((k : ℝ)-1)*y := by
  have e (i : Fin k) : (if i = a then x else y) = (if i = a then x-y else 0)+y := by
    split <;> ring
  simp_rw [e]
  rw [sum_add_distrib, sum_ite_eq']
  simp
  ring

private lemma two_spike (a b : Fin k) (ne : a ≠ b) (x y z : ℝ) :
    ∑ i, (if i = a then x else if i = b then y else z) = x + y + ((k : ℝ)-2)*z := by
  have e (i : Fin k) : (if i = a then x else if i = b then y else z) =
      (if i = a then x-z else 0) + (if i = b then y else z) := by
    by_cases h : i = a
    · simp [h,ne]
    simp [h]
  simp_rw [e]
  rw [sum_add_distrib, sum_ite_eq', one_spike]
  simp
  ring

private lemma uniformRR (hk : 10 ≤ k) (hr : 1 < R) :
    ∃ (m : ℕ) (W : Fin k → Fin m → ℝ), IsPureLDP R W ∧
      condEntropy (uniformPrior k) W = tierEntropy R 1 ((k:ℝ)-1) := by
  let w := fun a i : Fin k => if i = a then R else 1
  have kp : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : 0 < R := by linarith
  have den : 0 < R+((k:ℝ)-1) := by linarith
  apply buildUniform (by omega) w den
  · exact fun _ _ => ite_nonneg pos.le zero_le_one
  · intro i
    simp_rw [w, eq_comm (a := i)]
    rw [one_spike, mul_one]
  · intro i j _
    rw [mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro a _
    apply max_eq_left
    unfold w
    split_ifs <;> nlinarith
  · have col (a : Fin k) :
        entropyMass (w a) = (R + ((k:ℝ)-1)) * tierEntropy R 1 ((k:ℝ)-1) := by
      unfold entropyMass w
      simp only [apply_ite Real.negMulLog, one_spike, Real.negMulLog_one, mul_one, mul_zero, add_zero]
      rw [tierFormula pos (by linarith : 0 < 1*R+((k:ℝ)-1)), one_mul, mul_sub,
        mul_div_cancel₀ _ den.ne', Real.negMulLog_def]
      ring
    simp_rw [col]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]


private def three (R : ℝ) (p : Fin k × Fin k) (i : Fin k) :=
  if p.1 = p.2 then 0 else if i = p.1 then R^2 else if i = p.2 then 1 else R

private lemma three_row (i : Fin k) :
    ∑ p, three R p i = ((k:ℝ)-1)*S3 k R := by
  have row (a : Fin k) : ∑ b, three R (a,b) i =
      if a = i then ((k:ℝ)-1)*R^2 else 1 + ((k:ℝ)-2)*R := by
    by_cases h : a = i
    · subst a
      simp only [three, if_true]
      simp_rw [eq_comm (a := i)]
      rw [one_spike, zero_add]
    rw [if_neg h]
    simp only [three, if_neg (Ne.symm h)]
    simp_rw [eq_comm (a := a), eq_comm (a := i)]
    rw [two_spike _ _ h, zero_add]
  rw [Fintype.sum_prod_type]
  simp_rw [row]
  rw [one_spike]
  unfold S3
  ring

private lemma three_defect (hr : 1 < R) (i j : Fin k) :
    ∑ p, max 0 (three R p i - R * three R p j) ≤ R*(R-1) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : Fin k, ∑ b : Fin k, if a = i then (if b = j then R*(R-1) else 0) else 0 := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      by_cases e : a = b
      · simp only [three,if_pos e,mul_zero,sub_zero,max_self]
        exact ite_nonneg (ite_nonneg (by nlinarith) le_rfl) le_rfl
      have pos : 0 < R := by linarith
      have big := mul_le_mul_of_nonneg_left (show 1 ≤ R^2 by nlinarith) pos.le
      have bigger := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) pos.le
      simp only [three, if_neg e, eq_comm (a := a) (b := i), eq_comm (a := b) (b := j)]
      split_ifs <;> apply max_le <;> nlinarith
    _ = _ := by
      simp_rw [sum_ite_irrel]
      simp

private lemma three_mass (hk : (10 : ℝ) ≤ k) (hr : 1 < R) (a b : Fin k) :
    entropyMass (three R (a,b)) = if b = a then 0 else S3 k R * entropy3 k R := by
  have pos : 0 < R := by linarith
  have sp := S_pos hk hr
  by_cases e : a = b
  · subst b; simp [entropyMass,three]
  rw [if_neg (Ne.symm e)]
  simp only [entropyMass, three, if_neg e, apply_ite Real.negMulLog,
    two_spike a b e, Real.negMulLog_one]
  rw [show R^2+1+((k:ℝ)-2)*R = S3 k R by unfold S3; ring,
    entropy3, if_pos (And.intro pos sp), ratio, if_pos sp, mul_sub, mul_div_cancel₀ _ sp.ne']
  simp only [Real.negMulLog_def, Real.log_pow]
  push_cast
  ring

private lemma uniformThree (hk : 10 ≤ k) (hr : 1 < R) :
    ∃ (m : ℕ) (W : Fin k → Fin m → ℝ), IsApproxLDP R (defect3 k R) W ∧
      condEntropy (uniformPrior k) W = entropy3 k R := by
  have kp : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : 0 < R := by linarith
  have den : 0 < ((k:ℝ)-1)*S3 k R := mul_pos (by linarith) (S_pos kp hr)
  apply buildUniform (by omega) (three R) den
  · intro p i
    unfold three
    split_ifs <;> positivity
  · exact three_row
  · intro i j _
    rw [defect3, ratio, if_pos den, mul_div_cancel₀ _ den.ne']
    exact three_defect hr i j
  · rw [Fintype.sum_prod_type]
    simp_rw [three_mass kp hr, one_spike]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

theorem uniform_shannon_reveal_mixture_fails_all_k_ge_10 (hk : 10 ≤ k)
    (hd : 0 < δ) (hd' : δ < 1) :
    let R := (k:ℝ) * ((k:ℝ)-8)
    ∃ (m : ℕ) (W : Fin k → Fin m → ℝ), IsApproxLDP R δ W ∧
      (1-δ) * pureUniformMI k R + δ * Real.log k < mutualInfo (uniformPrior k) W := by
  intro R
  have kp : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 < R := rate_positive kp
  obtain ⟨_,_,hw,he⟩ := uniformRR hk hr
  obtain ⟨_,_,hv,hv'⟩ := uniformThree hk hr
  obtain ⟨lo,hi⟩ := defect3_range kp hr
  have gap := hv'.trans_lt (entropy3_gap kp hr (gain_all hk rfl))
  obtain ⟨m,W,hW,h⟩ := spread (uniform_prior (k := k) (by omega)) hr.le lo hi hw he hv gap hd hd'
  refine ⟨m,W,hW,?_⟩
  rw [mutualInfo, uniform_entropy (by omega), pureUniformMI, if_pos (show 0 < k by omega),
    pure_one hk rfl]
  linarith only [h]

end BeyondRevealMixtureALDP
