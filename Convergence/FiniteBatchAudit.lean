import Convergence.Pisa
import Convergence.MinVarOverlap
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Topology.Order.Compact

/-! Finite-batch discrepancy with the attained sharp pair diameter. A batch of length
n+1 is a map from Fin (n+1) to the finite sample type: repetitions are permitted.
The gradient maps need only be continuous relative to the compact manifold. -/

noncomputable section
open scoped BigOperators InnerProductSpace
namespace Convergence.FiniteBatchAudit

variable {I X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem attained_pair_diameter [Fintype I] [Nonempty I] (M : Set X)
    (hM : IsCompact M) (hne : M.Nonempty) (g : I → X → V)
    (hc : ∀ i, ContinuousOn (g i) M) :
    ∃ i j w, w ∈ M ∧ ∀ k l u, u ∈ M → ‖g k u - g l u‖ ≤ ‖g i w - g j w‖ := by
  classical
  let pairGap (q : I × I) (w : X) := ‖g q.1 w - g q.2 w‖
  have hpeak (q : I × I) : ∃ w ∈ M, IsMaxOn (pairGap q) M w :=
    hM.exists_isMaxOn hne (((hc q.1).sub (hc q.2)).norm)
  choose peak hmem hmax using hpeak
  obtain ⟨q, _, hq⟩ := Finset.univ.exists_max_image
    (fun q : I × I => pairGap q (peak q)) Finset.univ_nonempty
  refine ⟨q.1, q.2, peak q, hmem q, ?_⟩
  intro k l u hu
  exact ((isMaxOn_iff.mp (hmax (k,l))) u hu).trans (hq (k,l) (Finset.mem_univ _))

private theorem centered_combo {J : Type*} (s : Finset J) (a : J → ℝ) (x : J → V) (y : V)
    (ha : ∑ i ∈ s, a i = 1) :
    (∑ i ∈ s, a i • x i) - y = ∑ i ∈ s, a i • (x i - y) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha, one_smul]

/-- Two arbitrary finite convex combinations differ by at most the cross diameter. -/
theorem convex_batch_difference {J K : Type*} (S : Finset J) (T : Finset K)
    (a : J → ℝ) (b : K → ℝ) (x : J → V) (y : K → V) (D : ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ j ∈ T, 0 ≤ b j)
    (ha1 : ∑ i ∈ S, a i = 1) (hb1 : ∑ j ∈ T, b j = 1)
    (hxy : ∀ i ∈ S, ∀ j ∈ T, ‖x i - y j‖ ≤ D) :
    ‖(∑ i ∈ S, a i • x i) - ∑ j ∈ T, b j • y j‖ ≤ D := by
  rw [centered_combo S a x _ ha1]
  apply Pisa.weighted_gradient_bound S a _ D ha ha1
  intro i hi
  rw [norm_sub_rev, centered_combo T b y (x i) hb1]
  apply Pisa.weighted_gradient_bound T b _ D hb hb1
  intro j hj
  rw [norm_sub_rev]
  exact hxy i hi j hj

def batchMean {n : ℕ} (b : Fin (n+1) → I) (g : I → X → V) (w : X) : V :=
  ∑ t : Fin (n+1), (Fintype.card (Fin (n+1)) : ℝ)⁻¹ • g (b t) w

/-- Bound all nonempty batches, including the full batch and lists with repeated
indices, by the same attained finite diameter. The conclusion includes compression
by any given orthogonal tangent projector independently at each common point. -/
theorem finite_batch_discrepancy [Fintype I] [Nonempty I] (M : Set X)
    (hM : IsCompact M) (hne : M.Nonempty) (g : I → X → V)
    (hc : ∀ i, ContinuousOn (g i) M) :
    ∃ i j w, w ∈ M ∧
      (∀ k l u, u ∈ M → ‖g k u - g l u‖ ≤ ‖g i w - g j w‖) ∧
      ∀ (n m : ℕ) (b : Fin (n+1) → I) (c : Fin (m+1) → I) (u : X), u ∈ M →
      ∀ (T : Submodule ℝ V) [T.HasOrthogonalProjection],
      let δ := batchMean b g u - batchMean c g u
      ‖T.orthogonalProjection δ‖ ≤ ‖δ‖ ∧ ‖δ‖ ≤ ‖g i w - g j w‖ := by
  obtain ⟨i,j,w,hw,hdiam⟩ := attained_pair_diameter M hM hne g hc
  refine ⟨i,j,w,hw,hdiam,?_⟩
  intro n m b c u hu T _
  constructor
  · apply (T.orthogonalProjection.le_opNorm _).trans
    simpa using mul_le_mul_of_nonneg_right T.orthogonalProjection_norm_le (norm_nonneg _)
  · unfold batchMean
    apply convex_batch_difference
    · intro k _; positivity
    · intro l _; positivity
    · simpa using Pisa.uniform_weights_sum_one (Finset.univ : Finset (Fin (n+1))) Finset.univ_nonempty
    · simpa using Pisa.uniform_weights_sum_one (Finset.univ : Finset (Fin (m+1))) Finset.univ_nonempty
    · intro k _ l _
      exact hdiam (b k) (c l) u hu

#print axioms attained_pair_diameter
#print axioms convex_batch_difference
#print axioms finite_batch_discrepancy

section FixedSize

open Convergence.MinVarOverlap (mean)

private theorem mean_difference_le {S T : Finset I} (g : I → V) {D : ℝ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : ∀ i ∈ S, ∀ j ∈ T, ‖g i - g j‖ ≤ D) :
    ‖mean S g - mean T g‖ ≤ D := by
  classical
  simpa only [MinVarOverlap.mean, Finset.smul_sum] using convex_batch_difference S T
    (fun _ => (S.card : ℝ)⁻¹) (fun _ => (T.card : ℝ)⁻¹) g g D
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (Pisa.uniform_weights_sum_one S hS) (Pisa.uniform_weights_sum_one T hT) hd

private theorem card_smul_mean (S : Finset I) (g : I → V) (hS : S.Nonempty) :
    (S.card : ℝ) • mean S g = ∑ i ∈ S, g i := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hS)
  simp [MinVarOverlap.mean, smul_smul, hc]

private theorem equal_card_sum_difference (S T : Finset I) (g : I → V) {D : ℝ}
    (hc : S.card = T.card) (hd : ∀ i ∈ S, ∀ j ∈ T, ‖g i - g j‖ ≤ D) :
    ‖(∑ i ∈ S, g i) - ∑ j ∈ T, g j‖ ≤ (S.card : ℝ) * D := by
  classical
  by_cases hs : S.Nonempty
  · have ht := Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hs)
    have hsum : (S.card : ℝ) • (mean S g - mean T g) =
        (∑ i ∈ S, g i) - ∑ j ∈ T, g j := by
      rw [smul_sub, card_smul_mean S g hs, hc, card_smul_mean T g ht]
    rw [← hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ))]
    exact mul_le_mul_of_nonneg_left (mean_difference_le g hs ht hd) (by positivity)
  · have hs₀ := Finset.not_nonempty_iff_eq_empty.mp hs
    have ht₀ : T = ∅ := Finset.card_eq_zero.mp (by simp [← hc, hs₀])
    simp [hs₀, ht₀]

/-- Between any two q-subsets of N samples, the diameter coefficient is at most
`min 1 ((N-q)/q)`. Their sum difference is also the opposite difference of the two
complement sums. No sampling distribution enters the estimate. -/
theorem fixed_size_batch_difference {U S T : Finset I} (g : I → V) {D : ℝ}
    (hS : S ⊆ U) (hT : T ⊆ U) (hs : S.Nonempty) (hc : S.card = T.card)
    (hD : 0 ≤ D) (hd : ∀ i ∈ U, ∀ j ∈ U, ‖g i - g j‖ ≤ D) :
    ‖mean S g - mean T g‖ ≤ min 1 (((U.card : ℝ) - S.card) / S.card) * D := by
  classical
  have ht := Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hs)
  have hq : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have h₁ := mean_difference_le g hs ht (fun i hi j hj => hd i (hS hi) j (hT hj))
  have hcS := Finset.card_sdiff_add_card_eq_card hS
  have hcT := Finset.card_sdiff_add_card_eq_card hT
  have hc' : (U \ T).card = (U \ S).card := by omega
  have hsum := equal_card_sum_difference (U \ T) (U \ S) g hc'
    (fun i hi j hj => hd i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1)
  have hcomplement : (∑ i ∈ U \ T, g i) - ∑ j ∈ U \ S, g j =
      (∑ i ∈ S, g i) - ∑ j ∈ T, g j := by
    have hA : (∑ i ∈ U \ S, g i) + ∑ i ∈ S, g i = ∑ i ∈ U, g i := Finset.sum_sdiff hS
    have hB : (∑ i ∈ U \ T, g i) + ∑ i ∈ T, g i = ∑ i ∈ U, g i := Finset.sum_sdiff hT
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using hB.trans hA.symm
  have hmeans : (S.card : ℝ) • (mean S g - mean T g) =
      (∑ i ∈ S, g i) - ∑ j ∈ T, g j := by
    rw [smul_sub, card_smul_mean S g hs, hc, card_smul_mean T g ht]
  rw [hcomplement, ← hmeans, norm_smul, Real.norm_eq_abs, abs_of_pos hq] at hsum
  have hcard : ((U \ T).card : ℝ) + S.card = U.card := by
    exact_mod_cast (show (U \ T).card + S.card = U.card by omega)
  rw [min_mul_of_nonneg _ _ hD, one_mul, le_min_iff]
  refine ⟨h₁, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  nlinarith only [hsum, congrArg (fun t : ℝ => t * D) hcard]

/-- A q-subset compared with the full population has coefficient (N-q)/N. -/
theorem fixed_size_batch_full_difference {U S : Finset I} (g : I → V) {D : ℝ}
    (hS : S ⊆ U) (hs : S.Nonempty)
    (hd : ∀ i ∈ U, ∀ j ∈ U, ‖g i - g j‖ ≤ D) :
    ‖mean S g - mean U g‖ ≤ (((U.card : ℝ) - S.card) / U.card) * D := by
  classical
  have hu := hs.mono hS
  have hN : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hu
  let error i := g i - mean S g
  have he (i : I) (hi : i ∈ U) : ‖error i‖ ≤ D := by
    simpa [error, MinVarOverlap.mean] using
      mean_difference_le g (Finset.singleton_nonempty i) hs
        (fun j hj k hk => hd j (by simpa only [Finset.mem_singleton.mp hj] using hi) k (hS hk))
  have hcent (A : Finset I) (ha : A.Nonempty) : (∑ i ∈ A, error i) =
      (A.card : ℝ) • (mean A g - mean S g) := by
    rw [smul_sub, card_smul_mean A g ha]
    simp only [error, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hz : ∑ i ∈ S, error i = 0 := by rw [hcent S hs, sub_self, smul_zero]
  have hsum : (∑ i ∈ U \ S, error i) + ∑ i ∈ S, error i = ∑ i ∈ U, error i :=
    Finset.sum_sdiff hS
  rw [hz, add_zero, hcent U hu] at hsum
  have hbound : ‖∑ i ∈ U \ S, error i‖ ≤ ((U \ S).card : ℝ) * D := by
    calc
      _ ≤ ∑ i ∈ U \ S, ‖error i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ U \ S, D := Finset.sum_le_sum (fun i hi => he i (Finset.mem_sdiff.mp hi).1)
      _ = _ := by simp
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos hN, norm_sub_rev] at hbound
  have hcard : ((U \ S).card : ℝ) + S.card = U.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hS
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  nlinarith only [hbound, congrArg (fun t : ℝ => t * D) hcard]

end FixedSize
end Convergence.FiniteBatchAudit

