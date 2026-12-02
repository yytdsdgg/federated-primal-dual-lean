import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!+# Current nonsmooth composite algorithm: vector certificates and Bregman bookkeeping

The subgradient predicates below are the actual global supporting inequalities on a real
inner-product space. They are not assumptions of the desired stationarity bound. The model
certificate starts from a feasible direction, its endpoint subgradient, and tangent KKT.
Existence of this certificate and manifold projection geometry remain analytic interfaces.
-/

open scoped InnerProductSpace BigOperators

namespace Convergence.CurrentComposite

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The global supporting inequality defining a convex subgradient. -/
def IsSubgradient (r : V → ℝ) (x zeta : V) : Prop :=
  ∀ z : V, r x + ⟪zeta, z - x⟫_ℝ ≤ r z

/-- The global supporting inequality defining an epsilon subgradient. -/
def IsEpsSubgradient (r : V → ℝ) (x zeta : V) (eps : ℝ) : Prop :=
  ∀ z : V, r x + ⟪zeta, z - x⟫_ℝ - eps ≤ r z

/-- The oriented convex defect, with its supporting vector fixed at the second point. -/
def bregman (r : V → ℝ) (x a zeta : V) : ℝ :=
  r x - r a - ⟪zeta, x - a⟫_ℝ

theorem bregman_nonneg (r : V → ℝ) (x a zeta : V)
    (h : IsSubgradient r a zeta) : 0 ≤ bregman r x a zeta := by
  have hx := h x
  unfold bregman
  linarith

/-- B1: exact defect transfers an actual subgradient to an epsilon subgradient. -/
theorem subgradient_transfer (r : V → ℝ) (s a zeta : V)
    (h : IsSubgradient r a zeta) :
    IsEpsSubgradient r s zeta (bregman r s a zeta) := by
  intro x
  have hx := h x
  simp only [bregman, inner_sub_right] at *
  linarith

/-- B1: a Lipschitz function and a bounded supporting vector give the linear defect bound. -/
theorem bregman_le_lipschitz (r : V → ℝ) (s a zeta : V) (L : ℝ)
    (hr : |r s - r a| ≤ L * ‖s - a‖) (hzeta : ‖zeta‖ ≤ L) :
    bregman r s a zeta ≤ 2 * L * ‖s - a‖ := by
  have hfun := (abs_le.mp hr).2
  have hin := (abs_le.mp (abs_real_inner_le_norm zeta (s - a))).1
  have hmul := mul_le_mul_of_nonneg_right hzeta (norm_nonneg (s - a))
  unfold bregman
  linarith

/-- B1/B6: finite honest weighted averages preserve epsilon subgradient certificates. -/
theorem weighted_eps_subgradient {I : Type*} (ids : Finset I)
    (alpha : I → ℝ) (zeta : I → V) (eps : I → ℝ) (r : V → ℝ) (s : V)
    (ha : ∀ i ∈ ids, 0 ≤ alpha i) (hsum : ∑ i ∈ ids, alpha i = 1)
    (hsub : ∀ i ∈ ids, IsEpsSubgradient r s (zeta i) (eps i)) :
    IsEpsSubgradient r s (∑ i ∈ ids, alpha i • zeta i)
      (∑ i ∈ ids, alpha i * eps i) := by
  intro x
  have hsumle := Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (hsub i hi x) (ha i hi))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, one_mul] at hsumle
  simpa only [sum_inner, real_inner_smul_left] using hsumle

/-- The actual tangent quadratic composite model, expressed on the ambient space. -/
def compositeModel (r : V → ℝ) (s g : V) (beta mu : ℝ) (d : V) : ℝ :=
  ⟪g, d⟫_ℝ + beta / 2 * ‖d‖ ^ 2 + mu * r (s + d)

/-- Tangent KKT and the endpoint supporting inequality prove quadratic growth of the model. -/
theorem model_growth_of_kkt (r : V → ℝ) (s g d zeta : V)
    (T : Submodule ℝ V) (beta mu : ℝ) (hmu : 0 ≤ mu) (hd : d ∈ T)
    (hsub : IsSubgradient r (s + d) zeta)
    (hkkt : ∀ v ∈ T, ⟪g + beta • d + mu • zeta, v⟫_ℝ = 0) :
    ∀ v ∈ T, compositeModel r s g beta mu d + beta / 2 * ‖v - d‖ ^ 2 ≤
      compositeModel r s g beta mu v := by
  intro v hv
  have hsubv := hsub (s + v)
  have hdiff : s + v - (s + d) = v - d := by abel
  rw [hdiff] at hsubv
  have hscaled := mul_le_mul_of_nonneg_left hsubv hmu
  have hk := hkkt (v - d) (T.sub_mem hv hd)
  simp only [inner_add_left, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hk hscaled
  have hn := norm_sub_sq_real v d
  rw [real_inner_comm d v] at hn
  unfold compositeModel
  rw [hn]
  nlinarith

/-- Positive quadratic growth identifies the actual unique minimizer on the tangent subspace. -/
theorem model_unique_minimizer_of_kkt (r : V → ℝ) (s g d zeta : V)
    (T : Submodule ℝ V) (beta mu : ℝ) (hbeta : 0 < beta) (hmu : 0 ≤ mu)
    (hd : d ∈ T) (hsub : IsSubgradient r (s + d) zeta)
    (hkkt : ∀ v ∈ T, ⟪g + beta • d + mu • zeta, v⟫_ℝ = 0) :
    (∀ v ∈ T, compositeModel r s g beta mu d ≤ compositeModel r s g beta mu v) ∧
      (∀ v ∈ T, compositeModel r s g beta mu v ≤ compositeModel r s g beta mu d →
        v = d) := by
  have hg := model_growth_of_kkt r s g d zeta T beta mu hmu hd hsub hkkt
  have hb : 0 < beta / 2 := by positivity
  constructor
  · intro v hv
    have hh := hg v hv
    have hn := mul_nonneg hb.le (sq_nonneg ‖v - d‖)
    linarith
  · intro v hv hmin
    have hh := hg v hv
    have hn : ‖v - d‖ ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      by_contra hpos
      have hp := mul_pos hb (lt_of_not_ge hpos)
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

/-- B7: a true tangent model KKT certificate and an epsilon subgradient imply stationarity. -/
theorem stationarity_certificate (r : V → ℝ) (s g d zeta vbar A : V)
    (T : Submodule ℝ V) (beta mu eps : ℝ) (hbeta : 0 < beta) (hmu : 0 ≤ mu)
    (hd : d ∈ T) (hsub : IsSubgradient r (s + d) zeta)
    (hkkt : ∀ v ∈ T, ⟪g + beta • d + mu • zeta, v⟫_ℝ = 0)
    (heps : IsEpsSubgradient r s vbar eps)
    (hA : ∀ v ∈ T, ⟪A, v⟫_ℝ = ⟪g + mu • vbar, v⟫_ℝ) :
    (beta * ‖d‖) ^ 2 ≤ ‖A‖ ^ 2 + 2 * beta * mu * eps := by
  have hgrowth := model_growth_of_kkt r s g d zeta T beta mu hmu hd hsub hkkt
    0 T.zero_mem
  have he := heps (s + d)
  have hdiff : s + d - s = d := by abel
  rw [hdiff] at he
  have hscaled := mul_le_mul_of_nonneg_left he hmu
  have hAd := hA d hd
  simp only [inner_add_left, real_inner_smul_left] at hAd
  simp only [compositeModel, inner_zero_right, norm_zero, zero_pow, mul_zero,
    zero_add, add_zero, zero_sub, norm_neg] at hgrowth
  have henergy : beta * ‖d‖ ^ 2 + ⟪A, d⟫_ℝ ≤ mu * eps := by
    nlinarith
  have hscaledEnergy := mul_le_mul_of_nonneg_left henergy hbeta.le
  have hnorm := sq_nonneg ‖beta • d + A‖
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs] at hnorm
  rw [real_inner_comm A d] at hnorm
  simp only [mul_pow, sq_abs] at hnorm
  nlinarith

/-- The common anchor cancels in a difference of defects; no subgradient transfer is used. -/
theorem bregman_difference (r : V → ℝ) (s y a zeta : V) :
    bregman r s a zeta - bregman r y a zeta =
      r s - r y - ⟪zeta, s - y⟫_ℝ := by
  simp only [bregman, inner_sub_right]
  ring

/-- D37: the actual projected endpoint defect cancels exactly against the next reset. -/
theorem endpoint_reset_cancellation (r : V → ℝ) (s y z a zeta : V) :
    (bregman r z a zeta - bregman r y a zeta) +
      (bregman r s a zeta - bregman r z a zeta) =
      r s - r y - ⟪zeta, s - y⟫_ℝ := by
  simp only [bregman, inner_sub_right]
  ring

/-- D29: the exact raw model gap includes the supporting defect, not just strong convexity. -/
theorem raw_model_gap (r : V → ℝ) (y c u zeta : V) (beta mu : ℝ)
    (hkkt : ⟪c + beta • u + mu • zeta, u⟫_ℝ = 0) :
    compositeModel r y c beta mu 0 - compositeModel r y c beta mu u =
      beta / 2 * ‖u‖ ^ 2 + mu * bregman r y (y + u) zeta := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hkkt
  simp only [compositeModel, bregman, inner_zero_right, norm_zero, zero_pow,
    mul_zero, zero_add, add_zero, inner_sub_right, inner_add_right]
  nlinarith

/-- D31: the clipped affine-model identity uses the subgradient at the raw endpoint. -/
theorem clipped_affine_gap (r : V → ℝ) (y c u zeta : V) (beta mu t : ℝ)
    (hkkt : ⟪c + beta • u + mu • zeta, u⟫_ℝ = 0) :
    ⟪c, t • u⟫_ℝ + mu * (r (y + t • u) - r y) =
      -beta * t * ‖u‖ ^ 2 -
        mu * (bregman r y (y + u) zeta - bregman r (y + t • u) (y + u) zeta) := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hkkt
  have ht := congrArg (fun x : ℝ => t * x) hkkt
  simp only [mul_zero] at ht
  simp only [bregman, inner_sub_right, inner_add_right, real_inner_smul_right]
  nlinarith

/-- D32: convexity retains at least a fraction t of the raw supporting defect. -/
theorem clipping_retains_defect (r : V → ℝ) (y u zeta : V) (t : ℝ)
    (hr : ConvexOn ℝ Set.univ r) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t * bregman r y (y + u) zeta ≤
      bregman r y (y + u) zeta - bregman r (y + t • u) (y + u) zeta := by
  have hc := hr.2 (Set.mem_univ y) (Set.mem_univ (y + u))
    (show 0 ≤ 1 - t by linarith) ht (show 1 - t + t = 1 by ring)
  have hid : (1 - t) • y + t • (y + u) = y + t • u := by
    simp only [sub_smul, one_smul, smul_add]
    abel
  rw [hid] at hc
  simp only [smul_eq_mul] at hc
  simp only [bregman, inner_sub_right, inner_add_right, real_inner_smul_right]
  nlinarith

/-- D33 before projection: convexity supplies the retained negative Bregman term. -/
theorem clipped_affine_descent (r : V → ℝ) (y c u zeta : V) (beta mu t : ℝ)
    (hr : ConvexOn ℝ Set.univ r) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hmu : 0 ≤ mu)
    (hkkt : ⟪c + beta • u + mu • zeta, u⟫_ℝ = 0) :
    ⟪c, t • u⟫_ℝ + mu * (r (y + t • u) - r y) ≤
      -beta * t * ‖u‖ ^ 2 - mu * t * bregman r y (y + u) zeta := by
  rw [clipped_affine_gap r y c u zeta beta mu t hkkt]
  have h := mul_le_mul_of_nonneg_left (clipping_retains_defect r y u zeta t hr ht ht1) hmu
  nlinarith

/-- D34: the exact projected endpoint identity; the projection remainder is a real vector. -/
theorem endpoint_regularized_increment (r : V → ℝ) (y c u zeta z : V)
    (beta mu t : ℝ) (hkkt : ⟪c + beta • u + mu • zeta, u⟫_ℝ = 0) :
    ⟪c, z - y⟫_ℝ + mu * (r z - r y) =
      -beta * t * ‖u‖ ^ 2 + ⟪c + mu • zeta, z - y - t • u⟫_ℝ +
        mu * (bregman r z (y + u) zeta - bregman r y (y + u) zeta) := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hkkt
  have ht := congrArg (fun x : ℝ => t * x) hkkt
  simp only [mul_zero] at ht
  simp only [bregman, inner_sub_right, inner_add_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_right]
  nlinarith

/-- D40 in finite weighted-increment form: all local defects telescope exactly. -/
theorem finite_defect_bookkeeping {I : Type*} (ids : Finset I) (r : V → ℝ)
    (y z a zeta : I → V) (s endpoint snext lastZeta : V)
    (hfun : ∑ i ∈ ids, (r (z i) - r (y i)) = r endpoint - r s)
    (hpath : ∑ i ∈ ids, (z i - y i) = endpoint - s) :
    (∑ i ∈ ids, (bregman r (z i) (a i) (zeta i) -
      bregman r (y i) (a i) (zeta i))) +
      (r snext - r endpoint - ⟪lastZeta, snext - endpoint⟫_ℝ) =
      r snext - r s - ⟪lastZeta, snext - s⟫_ℝ +
        ∑ i ∈ ids, ⟪lastZeta - zeta i, z i - y i⟫_ℝ := by
  simp only [bregman_difference, Finset.sum_sub_distrib, inner_sub_left]
  simp only [Finset.sum_sub_distrib] at hfun
  rw [hfun, ← inner_sum, hpath]
  simp only [inner_sub_right]
  ring

/-- D40 for an actual finite local trajectory: both telescoping premises are discharged. -/
theorem trajectory_defect_bookkeeping (r : V → ℝ) (y a zeta : ℕ → V)
    (E : ℕ) (snext lastZeta : V) :
    (∑ k ∈ Finset.range E, (bregman r (y (k + 1)) (a k) (zeta k) -
      bregman r (y k) (a k) (zeta k))) +
      (r snext - r (y E) - ⟪lastZeta, snext - y E⟫_ℝ) =
      r snext - r (y 0) - ⟪lastZeta, snext - y 0⟫_ℝ +
        ∑ k ∈ Finset.range E, ⟪lastZeta - zeta k, y (k + 1) - y k⟫_ℝ := by
  apply finite_defect_bookkeeping
  · exact Finset.sum_range_sub (fun k => r (y k)) E
  · exact Finset.sum_range_sub y E

/-- Actual weighted vector variance around an arbitrary center. -/
theorem weighted_centered_square {I : Type*} (ids : Finset I) (alpha : I → ℝ)
    (x : I → V) (c : V) :
    (∑ i ∈ ids, alpha i * ‖x i - c‖ ^ 2) =
      (∑ i ∈ ids, alpha i * ‖x i‖ ^ 2) -
        2 * ⟪∑ i ∈ ids, alpha i • x i, c⟫_ℝ +
        (∑ i ∈ ids, alpha i) * ‖c‖ ^ 2 := by
  simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_inner, real_inner_smul_left, Finset.mul_sum,
    Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Centering at the actual honest weighted mean gives the exact variance identity. -/
theorem weighted_variance_identity {I : Type*} (ids : Finset I) (alpha : I → ℝ)
    (x : I → V) (hsum : ∑ i ∈ ids, alpha i = 1) :
    (∑ i ∈ ids, alpha i * ‖x i - ∑ j ∈ ids, alpha j • x j‖ ^ 2) =
      (∑ i ∈ ids, alpha i * ‖x i‖ ^ 2) - ‖∑ i ∈ ids, alpha i • x i‖ ^ 2 := by
  rw [weighted_centered_square, hsum, real_inner_self_eq_norm_sq]
  ring

/-- Variance never exceeds the honest weighted second moment. -/
theorem weighted_variance_le_second_moment {I : Type*} (ids : Finset I)
    (alpha : I → ℝ) (x : I → V) (hsum : ∑ i ∈ ids, alpha i = 1) :
    (∑ i ∈ ids, alpha i * ‖x i - ∑ j ∈ ids, alpha j • x j‖ ^ 2) ≤
      ∑ i ∈ ids, alpha i * ‖x i‖ ^ 2 := by
  rw [weighted_variance_identity ids alpha x hsum]
  exact sub_le_self _ (sq_nonneg _)

end

end Convergence.CurrentComposite

#print axioms Convergence.CurrentComposite.bregman_nonneg
#print axioms Convergence.CurrentComposite.subgradient_transfer
#print axioms Convergence.CurrentComposite.bregman_le_lipschitz
#print axioms Convergence.CurrentComposite.weighted_eps_subgradient
#print axioms Convergence.CurrentComposite.model_growth_of_kkt
#print axioms Convergence.CurrentComposite.model_unique_minimizer_of_kkt
#print axioms Convergence.CurrentComposite.stationarity_certificate
#print axioms Convergence.CurrentComposite.bregman_difference
#print axioms Convergence.CurrentComposite.endpoint_reset_cancellation
#print axioms Convergence.CurrentComposite.raw_model_gap
#print axioms Convergence.CurrentComposite.clipped_affine_gap
#print axioms Convergence.CurrentComposite.clipping_retains_defect
#print axioms Convergence.CurrentComposite.clipped_affine_descent
#print axioms Convergence.CurrentComposite.endpoint_regularized_increment
#print axioms Convergence.CurrentComposite.finite_defect_bookkeeping
#print axioms Convergence.CurrentComposite.trajectory_defect_bookkeeping
#print axioms Convergence.CurrentComposite.weighted_centered_square
#print axioms Convergence.CurrentComposite.weighted_variance_identity
#print axioms Convergence.CurrentComposite.weighted_variance_le_second_moment
