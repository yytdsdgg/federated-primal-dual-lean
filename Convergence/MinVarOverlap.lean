import Convergence.CurrentComposite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.LinearCombination

/-! # Equal-weight minimum-variance aggregation

The proof bounds the actual finite-sample mean of any minimum-variance candidate of the
prescribed size. The common observations are used twice: their centered sum is also the
negative of the sum over the missing observations. This yields the sharp overlap factor.
-/

noncomputable section
namespace Convergence.MinVarOverlap

open scoped BigOperators

variable {I V : Type*} [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V]

def mean (S : Finset I) (z : I → V) : V := (S.card : ℝ)⁻¹ • ∑ i ∈ S, z i

def variance (S : Finset I) (z : I → V) : ℝ :=
  (∑ i ∈ S, ‖z i - mean S z‖ ^ 2) / S.card

omit [DecidableEq I] [NormedSpace ℝ V] in
private theorem sum_norm_bound (S : Finset I) (y : I → V) :
    ‖∑ i ∈ S, y i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖y i‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖y i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S y) 2).trans h

omit [DecidableEq I] in
private theorem card_mean (S : Finset I) (z : I → V) (h : 0 < S.card) :
    (S.card : ℝ) • mean S z = ∑ i ∈ S, z i := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp [mean, smul_smul, hc]

omit [DecidableEq I] in
private theorem residual_sum (S : Finset I) (z : I → V) (v : V) (h : 0 < S.card) :
    ∑ i ∈ S, (z i - v) = (S.card : ℝ) • (mean S z - v) := by
  rw [smul_sub, card_mean S z h, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
 
/-- Removing q points controls the shift of the mean by q/k times the full variance. -/
theorem subset_shift {K S : Finset I} (z : I → V) (hKS : K ⊆ S) (hk : 0 < K.card) :
    (K.card : ℝ) * ‖mean K z - mean S z‖ ^ 2 ≤
      ((S.card : ℝ) - K.card) * variance S z := by
  let y i := z i - mean S z
  let J := S \ K
  have hs := lt_of_lt_of_le hk (Finset.card_le_card hKS)
  have hKR : (0 : ℝ) < K.card := by exact_mod_cast hk
  have hSR : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hJR : (0 : ℝ) ≤ J.card := by positivity
  have hcard : (J.card : ℝ) + K.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hKS
  have hsum : (∑ i ∈ J, y i) + ∑ i ∈ K, y i = 0 := by
    rw [show (∑ i ∈ J, y i) + ∑ i ∈ K, y i = ∑ i ∈ S, y i from Finset.sum_sdiff hKS]
    dsimp only [y]
    rw [residual_sum S z _ hs, sub_self, smul_zero]
  have hnorm : ‖∑ i ∈ J, y i‖ = ‖∑ i ∈ K, y i‖ := by
    rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
  have lK := sum_norm_bound K y
  have lJ := sum_norm_bound J y
  rw [hnorm] at lJ
  have hdecomp :
      (∑ i ∈ J, ‖y i‖^2) + ∑ i ∈ K, ‖y i‖^2 = ∑ i ∈ S, ‖y i‖^2 :=
    Finset.sum_sdiff hKS
  have htotal : (S.card : ℝ) * ‖∑ i ∈ K, y i‖^2 ≤
      (K.card : ℝ) * J.card * ∑ i ∈ S, ‖y i‖^2 := by
    rw [← hcard, ← hdecomp]
    linarith [mul_le_mul_of_nonneg_left lK hJR, mul_le_mul_of_nonneg_left lJ hKR.le]
  have hn : ‖∑ i ∈ K, y i‖ = (K.card : ℝ) * ‖mean K z - mean S z‖ := by
    dsimp only [y]
    rw [residual_sum K z _ hk, norm_smul, Real.norm_eq_abs, abs_of_pos hKR]
  rw [hn] at htotal
  have hJ : (S.card : ℝ) - K.card = J.card := by linarith
  rw [hJ, variance, ← mul_div_assoc, le_div_iff₀ hSR]
  apply (mul_le_mul_left hKR).mp
  change _ ≤ _ * (_ * ∑ i ∈ S, ‖y i‖ ^ 2)
  nlinarith only [htotal]

/-- Any count-correct candidate that attains the minimum variance obeys the robust interface. -/
theorem minVar_bound [Fintype I] (S H : Finset I) (z : I → V) (b : ℕ)
    (hcount : H.card + b = Fintype.card I) (hsize : S.card = H.card)
    (hmajor : 2 * b < Fintype.card I)
    (hmin : ∀ C : Finset I, C.card = H.card → variance S z ≤ variance C z) :
    ‖mean S z - mean H z‖ ^ 2 ≤
      (4 * (b : ℝ) / (Fintype.card I - 2 * (b : ℝ))) * variance H z := by
  let K := S ∩ H
  have hs : K ⊆ S := Finset.inter_subset_left
  have hh : K ⊆ H := Finset.inter_subset_right
  have hcap : (S ∪ H).card ≤ Fintype.card I := Finset.card_le_univ _
  have hsum := Finset.card_union_add_card_inter S H
  change (S ∪ H).card + K.card = S.card + H.card at hsum
  have hlow : Fintype.card I ≤ K.card + 2*b := by omega
  have hq : H.card ≤ K.card + b := by omega
  have hk : 0 < K.card := by omega
  have hKR : (0 : ℝ) < K.card := by exact_mod_cast hk
  have hqR : (H.card : ℝ) ≤ K.card + (b : ℝ) := by exact_mod_cast hq
  have hden : 0 < (Fintype.card I : ℝ) - 2 * (b : ℝ) := by
    have : 2 * (b : ℝ) < Fintype.card I := by exact_mod_cast hmajor
    linarith
  have hDR : (Fintype.card I : ℝ) - 2 * (b : ℝ) ≤ K.card := by
    have : (Fintype.card I : ℝ) ≤ K.card + 2*b := by exact_mod_cast hlow
    linarith
  have hv (C : Finset I) : 0 ≤ variance C z := by unfold variance; positivity
  have subS := subset_shift z hs hk
  have subH := subset_shift z hh hk
  rw [hsize] at subS
  have hfac : 0 ≤ (H.card : ℝ) - K.card := by
    exact sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hh)
  have h₁ := mul_le_mul_of_nonneg_left (hmin H rfl) hfac
  have h₂ := mul_le_mul_of_nonneg_right (show (H.card : ℝ) - K.card ≤ b by linarith) (hv H)
  have B₁ := subS.trans (h₁.trans h₂)
  have B₂ := subH.trans h₂
  have htri := dist_triangle (mean S z) (mean K z) (mean H z)
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev (mean S z) (mean K z)] at htri
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hadd : (‖mean K z - mean S z‖ + ‖mean K z - mean H z‖)^2 ≤
      2 * ‖mean K z - mean S z‖^2 + 2 * ‖mean K z - mean H z‖^2 := by
    nlinarith [sq_nonneg (‖mean K z - mean S z‖ - ‖mean K z - mean H z‖)]
  have hboth := mul_le_mul_of_nonneg_left (hsq.trans hadd) hKR.le
  have hD := mul_le_mul_of_nonneg_right hDR (sq_nonneg ‖mean S z - mean H z‖)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith only [hD, hboth, B₁, B₂]

/-- Return the first minimum in a fixed, data-independent list. -/
def choose (z : I → V) (first : Finset I) : List (Finset I) → Finset I
  | [] => first
  | head :: tail =>
    let other := choose z head tail
    if variance first z ≤ variance other z then first else other

omit [DecidableEq I] in
private theorem choose_spec (z : I → V) (A : Finset I) (xs : List (Finset I)) :
    choose z A xs ∈ A :: xs ∧
      ∀ C ∈ A :: xs, variance (choose z A xs) z ≤ variance C z := by
  induction xs generalizing A with
  | nil => simp [choose]
  | cons B xs ih =>
    rcases ih B with ⟨hmem, hmin⟩
    simp only [choose]
    split_ifs with h
    · refine ⟨List.mem_cons_self, ?_⟩
      intro C hc
      rcases List.mem_cons.mp hc with rfl | hh
      · exact le_rfl
      · exact h.trans (hmin _ hh)
    · refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
      intro C hc
      rcases List.mem_cons.mp hc with rfl | hh
      · exact le_of_not_ge h
      · exact hmin _ hh

/-- Fixed ordering of all candidates, independent of reports and honest identities. -/
def candidates [Fintype I] (h : ℕ) : List (Finset I) :=
  (Finset.univ.powersetCard h).toList

def minVar [Fintype I] (h : ℕ) (z : I → V) : V :=
  match candidates (I := I) h with
  | [] => 0
  | S :: tail => mean (choose z S tail) z

/-- Sharp bound for the actual deterministic count-parameterized rule. -/
theorem minVar_robust [Fintype I] (H : Finset I) (z : I → V) (b : ℕ)
    (hcount : H.card + b = Fintype.card I) (hmajor : 2 * b < Fintype.card I) :
    ‖minVar H.card z - mean H z‖ ^ 2 ≤
      (4 * (b : ℝ) / (Fintype.card I - 2 * (b : ℝ))) * variance H z := by
  have hc (C : Finset I) : C ∈ candidates (I := I) H.card ↔ C.card = H.card := by
    simp [candidates]
  unfold minVar
  split
  next he => simpa [he] using (hc H).2 rfl
  next S xs he =>
    have hs := choose_spec z S xs
    have hsize := (hc _).1 (he ▸ hs.1)
    apply minVar_bound _ H z b hcount hsize hmajor
    intro C hh
    apply hs.2
    rw [← he]
    exact (hc _).2 hh

section Measurability

omit [DecidableEq I] in
private theorem mean_continuous (S : Finset I) : Continuous (fun z : I → V => mean S z) := by
  unfold mean
  exact continuous_const.smul (continuous_finset_sum _ fun i _ => continuous_apply i)

omit [DecidableEq I] in
private theorem variance_continuous (S : Finset I) :
    Continuous (fun z : I → V => variance S z) := by
  unfold variance
  exact (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).sub (mean_continuous S)).norm.pow 2).div_const _

variable [MeasurableSpace (I → V)] [BorelSpace (I → V)]
variable [MeasurableSpace V] [BorelSpace V]

omit [DecidableEq I] in
private theorem choose_measurable (S : Finset I) (xs : List (Finset I)) :
    Measurable (fun z : I → V => mean (choose z S xs) z) ∧
      Measurable (fun z : I → V => variance (choose z S xs) z) := by
  classical
  induction xs generalizing S with
  | nil => exact ⟨(mean_continuous S).measurable, (variance_continuous S).measurable⟩
  | cons T xs ih =>
    rcases ih T with ⟨hm, hv⟩
    have hset := measurableSet_le (variance_continuous S).measurable hv
    constructor
    · have he : (fun z : I → V => mean (choose z S (T :: xs)) z) =
          fun z => if variance S z ≤ variance (choose z T xs) z
            then mean S z else mean (choose z T xs) z := by
        funext z
        by_cases h : variance S z ≤ variance (choose z T xs) z <;> simp only [choose, h, if_true, if_false]
      rw [he]
      exact Measurable.ite hset (mean_continuous S).measurable hm
    · have he : (fun z : I → V => variance (choose z S (T :: xs)) z) =
          fun z => if variance S z ≤ variance (choose z T xs) z
            then variance S z else variance (choose z T xs) z := by
        funext z
        by_cases h : variance S z ≤ variance (choose z T xs) z <;> simp only [choose, h, if_true, if_false]
      rw [he]
      exact Measurable.ite hset (variance_continuous S).measurable hv

omit [DecidableEq I] in
/-- Borel measurability of the fixed finite tie-breaking implementation. -/
theorem minVar_measurable [Fintype I] (h : ℕ) :
    Measurable (minVar h : (I → V) → V) := by
  cases hs : candidates (I := I) h with
  | nil =>
    have he : (minVar h : (I → V) → V) = fun _ => 0 := by
      funext z
      simp only [minVar, hs]
    rw [he]
    exact measurable_const
  | cons S xs =>
    have he : (minVar h : (I → V) → V) = fun z => mean (choose z S xs) z := by
      funext z
      simp only [minVar, hs]
    rw [he]
    exact (choose_measurable S xs (V := V)).1

end Measurability

#print axioms subset_shift
#print axioms minVar_bound
#print axioms minVar_robust
#print axioms minVar_measurable

end Convergence.MinVarOverlap
end
