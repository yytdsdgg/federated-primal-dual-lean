import Convergence.CurrentComposite
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-!
Actual operator-valued tangent-model descent. Geometry enters only through the separate
projection estimates in the manuscript; this file does not replace a matrix by a scalar.
-/

noncomputable section

namespace Convergence.PreconditionedModel

open scoped InnerProductSpace
open Convergence.CurrentComposite

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem matrix_clipped_gap (r : V → ℝ) (y c e u v : V)
    (B : V →L[ℝ] V) (mu t : ℝ)
    (hkkt : ⟪c + e + B u + mu • v, u⟫_ℝ = 0) :
    ⟪c, t • u⟫_ℝ + mu * (r (y + t • u) - r y) =
      -t * ⟪B u, u⟫_ℝ - ⟪e, t • u⟫_ℝ -
        mu * (bregman r y (y + u) v - bregman r (y + t • u) (y + u) v) := by
  simp only [inner_add_left, real_inner_smul_left] at hkkt
  have ht := congrArg (fun x : ℝ => t * x) hkkt
  simp only [mul_zero] at ht
  simp only [bregman, inner_sub_right, inner_add_right, real_inner_smul_right]
  nlinarith

theorem matrix_clipped_descent (r : V → ℝ) (y c e u v : V)
    (B : V →L[ℝ] V) (mu t : ℝ)
    (hr : ConvexOn ℝ Set.univ r) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hmu : 0 ≤ mu)
    (hv : IsSubgradient r (y + u) v)
    (hkkt : ⟪c + e + B u + mu • v, u⟫_ℝ = 0) :
    ⟪c, t • u⟫_ℝ + mu * (r (y + t • u) - r y) ≤
      -t * ⟪B u, u⟫_ℝ - ⟪e, t • u⟫_ℝ := by
  rw [matrix_clipped_gap r y c e u v B mu t hkkt]
  have hg := clipping_retains_defect r y u v t hr ht ht1
  have hb := bregman_nonneg r y (y + u) v hv
  have hn : 0 ≤ bregman r y (y + u) v - bregman r (y + t • u) (y + u) v := by
    nlinarith [mul_nonneg ht hb]
  linarith [mul_nonneg hmu hn]

theorem scaled_quadratic (B : V →L[ℝ] V) (u : V) (t : ℝ) :
    ⟪B (t • u), t • u⟫_ℝ = t ^ 2 * ⟪B u, u⟫_ℝ := by
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem clipped_matrix_scaling (B : V →L[ℝ] V) (u : V) (t : ℝ) (ht : t ≠ 0) :
    t * ⟪B u, u⟫_ℝ = ⟪B (t • u), t • u⟫_ℝ / t := by
  rw [scaled_quadratic]
  field_simp
  ring

theorem raw_direction_bound (m F a : ℝ)
    (hm : 0 < m) (hF : 0 ≤ F) (ha : 0 ≤ a) (hmodel : m * a ^ 2 ≤ F * a) :
    a ≤ F / m := by
  apply (le_div_iff₀ hm).mpr
  by_cases hz : a = 0
  · simp [hz, hF]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have h := (mul_le_mul_right hap).mp
      (show (a * m) * a ≤ F * a by nlinarith [hmodel])
    exact h

theorem actual_operator_residual_bound (B : V →L[ℝ] V) (u : V)
    (M m F : ℝ) (_hm : 0 < m) (hM : ‖B‖ ≤ M) (hu : ‖u‖ ≤ F / m) :
    ‖B u‖ ≤ M * (F / m) := by
  have hM0 : 0 ≤ M := (norm_nonneg B).trans hM
  calc
    ‖B u‖ ≤ ‖B‖ * ‖u‖ := B.le_opNorm u
    _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg u)
    _ ≤ M * (F / m) := mul_le_mul_of_nonneg_left hu hM0

#print axioms matrix_clipped_gap
#print axioms matrix_clipped_descent
#print axioms scaled_quadratic
#print axioms clipped_matrix_scaling
#print axioms raw_direction_bound
#print axioms actual_operator_residual_bound

/-- Descent in the affine part of the tangent model at its full KKT direction. -/
theorem full_step_descent (r : V → ℝ) (y c e d v : V) (B : V →L[ℝ] V) (μ : ℝ)
    (hμ : 0 ≤ μ) (hv : IsSubgradient r (y + d) v)
    (hkkt : ⟪c + e + B d + μ • v, d⟫_ℝ = 0) :
    ⟪c, d⟫_ℝ + μ * (r (y + d) - r y) ≤ -⟪B d, d⟫_ℝ - ⟪e, d⟫_ℝ := by
  have hs := hv y
  rw [show y - (y + d) = -d by abel, inner_neg_right] at hs
  simp only [inner_add_left, real_inner_smul_left] at hkkt
  linarith [mul_le_mul_of_nonneg_left hs hμ]

end Convergence.PreconditionedModel
