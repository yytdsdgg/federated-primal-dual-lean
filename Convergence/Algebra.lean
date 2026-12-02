import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic identities for the actual ambient primal-dual updates.
These statements do not assume any conclusion about the iterates or their convergence.
-/

namespace Convergence.Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped InnerProductSpace

/-- The corrected energy is an exact square; no bound on the multiplier is needed. -/
theorem complete_square (p d : V) (s : ℝ) (hs : 0 < s) :
    ⟪p, d⟫_ℝ + s / 2 * ‖d‖ ^ 2 + ‖p‖ ^ 2 / (2 * s) =
      s / 2 * ‖d + s⁻¹ • p‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  rw [real_inner_comm d p]
  simp only [mul_pow, sq_abs]
  field_simp [ne_of_gt hs]
  ring

/-- Exact increment of the multiplier correction when the penalty changes. -/
theorem dual_energy_increment (p d : V) (s S : ℝ) (hs : 0 < s) (hS : 0 < S) :
    ‖p + S • d‖ ^ 2 / (2 * S) - ‖p‖ ^ 2 / (2 * s) =
      (1 / (2 * S) - 1 / (2 * s)) * ‖p‖ ^ 2 + ⟪p, d⟫_ℝ + S / 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  field_simp [ne_of_gt hs, ne_of_gt hS]
  ring

/-- One client's contribution to the sweep identity, after the server block is removed.
`a` is the quadratic form of the preconditioner at the endpoint displacement.
-/
theorem sweep_identity (p d q : V) (s S a fz fx fs : ℝ) :
    fz - fx + ⟪p + S • d, d⟫_ℝ - ⟪p, q⟫_ℝ +
        S / 2 * ‖d‖ ^ 2 - s / 2 * ‖q‖ ^ 2 =
      (fz - fs + ⟪p, d⟫_ℝ + S / 2 * ‖d‖ ^ 2 + a / 2) +
        (fs - fx - ⟪p, q⟫_ℝ - s / 2 * ‖q‖ ^ 2) - a / 2 + S * ‖d‖ ^ 2 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- The endpoint identity retains clipping and projection errors through z - y - xiHat.
Only the tangent-model first-order equation is assumed; no ambient optimality is assumed.
-/
theorem endpoint_identity (P A : V →ₗ[ℝ] V) (g p y z anchor xiHat : V) (S : ℝ)
    (hopt : P (g + p + S • (y - anchor) + A (y - anchor) +
      S • xiHat + A xiHat) = 0) :
    P (g + (p + S • (z - anchor)) + A (z - anchor)) =
      P (S • (z - y - xiHat) + A (z - y - xiHat)) := by
  have hid :
      (g + p + S • (y - anchor) + A (y - anchor) + S • xiHat + A xiHat) +
          (S • (z - y - xiHat) + A (z - y - xiHat)) =
        g + (p + S • (z - anchor)) + A (z - anchor) := by
    simp only [smul_sub, map_sub]
    abel
  rw [← hid, map_add, hopt, zero_add]

/-- Each corrected local energy is bounded below by the objective value. -/
theorem corrected_energy_lower_bound (p d : V) (s f lower : ℝ)
    (hs : 0 < s) (hf : lower ≤ f) :
    lower ≤ f + ⟪p, d⟫_ℝ + s / 2 * ‖d‖ ^ 2 + ‖p‖ ^ 2 / (2 * s) := by
  have hid := complete_square p d s hs
  have hnonneg : 0 ≤ s / 2 * ‖d + s⁻¹ • p‖ ^ 2 := by positivity
  linarith

/-- Actual local decrease from the tangent-model inequality and projection remainder.
The Taylor inequality is explicitly supplied by ambient gradient smoothness;
the remainder and displacement premises are supplied by the geometric lemma.
-/
theorem local_actual_change (g xi e : V) (d s eps CP M L aR : ℝ)
    (_hCP : 0 ≤ CP) (hM : 0 ≤ M) (hL : 0 ≤ L) (_haR : 0 ≤ aR)
    (hoptimal : ⟪g, xi⟫_ℝ ≤ -s * ‖xi‖ ^ 2 + eps * ‖xi‖)
    (hrem : ‖e‖ ≤ CP * ‖xi‖ ^ 2) (hgrad : ‖g‖ ≤ M)
    (hdisp : ‖xi + e‖ ≤ aR * ‖xi‖)
    (hsmooth : d ≤ ⟪g, xi + e⟫_ℝ + L / 2 * ‖xi + e‖ ^ 2) :
    d ≤ -(s - CP * M - L / 2 * aR ^ 2) * ‖xi‖ ^ 2 + eps * ‖xi‖ := by
  have hinner : ⟪g, e⟫_ℝ ≤ M * (CP * ‖xi‖ ^ 2) := by
    calc
      ⟪g, e⟫_ℝ ≤ ‖g‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ M * (CP * ‖xi‖ ^ 2) := mul_le_mul hgrad hrem (norm_nonneg _) hM
  have hsquare : ‖xi + e‖ ^ 2 ≤ aR ^ 2 * ‖xi‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (xi + e)) hdisp]
  have hquad := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ L / 2 by positivity)
  rw [inner_add_right] at hsmooth
  nlinarith

end Convergence.Algebra

#print axioms Convergence.Algebra.complete_square
#print axioms Convergence.Algebra.dual_energy_increment
#print axioms Convergence.Algebra.sweep_identity
#print axioms Convergence.Algebra.endpoint_identity
#print axioms Convergence.Algebra.corrected_energy_lower_bound
#print axioms Convergence.Algebra.local_actual_change
