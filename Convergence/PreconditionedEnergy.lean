import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Vector energy identities for the current preconditioned multi-local-step method.

The vector lemmas derive the residual difference estimate from the virtual-multiplier
identities and an operator-norm bound. No desired Lyapunov descent is an axiom. The
finite-sum lemmas are explicitly conditional accounting certificates; they do not assert
that the manifold algorithm has a lower-bounded decreasing Lyapunov function.
-/

open scoped BigOperators

namespace Convergence.PreconditionedEnergy

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- The two-square estimate is valid for actual vectors, not merely scalar placeholders. -/
theorem norm_sub_sq_le_two (x y : V) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_sub_le x y
  have h0 := norm_nonneg (x - y)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- A genuine bounded linear preconditioner supplies the required residual norm bound. -/
theorem residual_bound_of_operator (Q : V →L[ℝ] V) (u : V) (rho K : ℝ)
    (hrho : 0 ≤ rho) (hQ : rho * ‖Q‖ ≤ K) :
    ‖rho • Q u‖ ≤ K * ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrho]
  calc
    rho * ‖Q u‖ ≤ rho * (‖Q‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (Q.le_opNorm u) hrho
    _ ≤ K * ‖u‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hQ (norm_nonneg u)

/-- KKT plus the actual displacement gives the virtual-multiplier identity exactly. -/
theorem virtual_multiplier_identity (g p u q v n d : V) (sigma mu : ℝ)
    (hkkt : g + p + sigma • u + q + mu • v = n) :
    p + sigma • d = (-g - mu • v + n + sigma • (d - u)) - q := by
  rw [← hkkt, smul_sub]
  abel

omit [InnerProductSpace ℝ V] in
/-- Before absorption, retain the old-minus-new preconditioner energy. -/
theorem increment_energy_raw (pnext p hnext hprev q qprev : V)
    (hnext_id : pnext = hnext - q) (hprev_id : p = hprev - qprev) :
    ‖pnext - p‖ ^ 2 ≤ 2 * ‖hnext - hprev‖ ^ 2 +
      4 * (‖qprev‖ ^ 2 - ‖q‖ ^ 2) + 8 * ‖q‖ ^ 2 := by
  have hdiff : pnext - p = (hnext - hprev) - (q - qprev) := by
    rw [hnext_id, hprev_id]
    abel
  rw [hdiff]
  have h1 := norm_sub_sq_le_two (hnext - hprev) (q - qprev)
  have h2 := norm_sub_sq_le_two q qprev
  linarith

/-- A residual controlled by the raw direction is controlled by the multiplier increment
and by the complete projection/clipping defect. -/
theorem residual_sq_bound (dp d u eps q : V) (sigma K : ℝ)
    (hsigma : 0 < sigma) (hK : 0 ≤ K) (hdp : dp = sigma • d)
    (hu : u = d - eps) (hq : ‖q‖ ≤ K * ‖u‖) :
    ‖q‖ ^ 2 ≤ (2 * K ^ 2 / sigma ^ 2) * ‖dp‖ ^ 2 +
      2 * K ^ 2 * ‖eps‖ ^ 2 := by
  have hn : ‖dp‖ ^ 2 = sigma ^ 2 * ‖d‖ ^ 2 := by
    rw [hdp, norm_smul, Real.norm_eq_abs, abs_of_pos hsigma]
    ring
  have hq2 : ‖q‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
    have hp : 0 ≤ K * ‖u‖ := mul_nonneg hK (norm_nonneg u)
    nlinarith [norm_nonneg q]
  have hu2 : ‖u‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * ‖eps‖ ^ 2 := by
    rw [hu]
    exact norm_sub_sq_le_two d eps
  have hscaled := mul_le_mul_of_nonneg_left hu2 (sq_nonneg K)
  rw [hn]
  have heq : (2 * K ^ 2 / sigma ^ 2) * (sigma ^ 2 * ‖d‖ ^ 2) =
      2 * K ^ 2 * ‖d‖ ^ 2 := by
    field_simp
    ring
  rw [heq]
  nlinarith

/-- The absorption coefficient used in the handoff's preconditioner estimate. -/
def absorption (sigma K : ℝ) : ℝ := 1 - 16 * K ^ 2 / sigma ^ 2

theorem absorption_ge_three_quarters (sigma K : ℝ) (hsigma : 0 < sigma)
    (hK : 0 ≤ K) (hdom : 8 * K ≤ sigma) :
    (3 : ℝ) / 4 ≤ absorption sigma K := by
  have hs2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have hsq : 64 * K ^ 2 ≤ sigma ^ 2 := by nlinarith
  have hratio : 16 * K ^ 2 / sigma ^ 2 ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ hs2).2
    nlinarith
  unfold absorption
  linarith

/-- Absorption is proved before division, preserving the signed energy difference. -/
theorem increment_energy_absorbed (pnext p hnext hprev q qprev d u eps : V)
    (sigma K : ℝ) (hsigma : 0 < sigma) (hK : 0 ≤ K)
    (hnext_id : pnext = hnext - q) (hprev_id : p = hprev - qprev)
    (hdp : pnext - p = sigma • d) (hu : u = d - eps)
    (hq : ‖q‖ ≤ K * ‖u‖) :
    absorption sigma K * ‖pnext - p‖ ^ 2 ≤
      2 * ‖hnext - hprev‖ ^ 2 + 4 * (‖qprev‖ ^ 2 - ‖q‖ ^ 2) +
      16 * K ^ 2 * ‖eps‖ ^ 2 := by
  have hraw := increment_energy_raw pnext p hnext hprev q qprev hnext_id hprev_id
  have hres := residual_sq_bound (pnext - p) d u eps q sigma K hsigma hK hdp hu hq
  unfold absorption
  simp only [div_eq_mul_inv] at hres ⊢
  nlinarith only [hraw, hres]

/-- The complete vector estimate, valid for non-scalar operators and changing metrics. -/
theorem increment_energy_bound (pnext p hnext hprev q qprev d u eps : V)
    (sigma K : ℝ) (hsigma : 0 < sigma) (hK : 0 ≤ K) (hdom : 8 * K ≤ sigma)
    (hnext_id : pnext = hnext - q) (hprev_id : p = hprev - qprev)
    (hdp : pnext - p = sigma • d) (hu : u = d - eps)
    (hq : ‖q‖ ≤ K * ‖u‖) :
    ‖pnext - p‖ ^ 2 ≤
      (2 * ‖hnext - hprev‖ ^ 2 + 4 * (‖qprev‖ ^ 2 - ‖q‖ ^ 2) +
        16 * K ^ 2 * ‖eps‖ ^ 2) / absorption sigma K := by
  have hc := absorption_ge_three_quarters sigma K hsigma hK hdom
  have hpos : 0 < absorption sigma K := by linarith
  apply (le_div_iff₀ hpos).2
  simpa only [mul_comm (‖pnext - p‖ ^ 2)] using
    increment_energy_absorbed pnext p hnext hprev q qprev d u eps sigma K
      hsigma hK hnext_id hprev_id hdp hu hq

/-- The small-preconditioner region is disjoint from the earlier scalar local theorem. -/
theorem parameter_incompatibility (sigma K beta : ℝ) (hsigma : 0 < sigma)
    (hdom : 8 * K ≤ sigma) (hbeta : beta ≤ sigma + K) :
    beta ≤ 9 * sigma / 8 ∧ beta < 2 * sigma := by
  constructor <;> linarith

/-- Finite telescoping of the signed residual energy, with no convergence assumption. -/
theorem telescope_energy (A Q H P : ℕ → ℝ) (c Ch Cq Ce : ℝ) (N : ℕ)
    (hstep : ∀ k < N, c * A k ≤ Ch * H k + Cq * (Q k - Q (k + 1)) + Ce * P k) :
    c * ∑ k ∈ Finset.range N, A k ≤
      Ch * ∑ k ∈ Finset.range N, H k + Cq * (Q 0 - Q N) +
        Ce * ∑ k ∈ Finset.range N, P k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self N)))
    have hlast := hstep N (Nat.lt_succ_self N)
    simp only [Finset.sum_range_succ]
    linarith

/-- Exact accounting: the residual-energy correction removes the boundary q increment.
The two hypotheses are block accounting and a derived dual budget, not a descent axiom. -/
theorem corrected_round_accounting (Lnew Lold base dual Qnew Qold H P E sigma Ch Cq Ce : ℝ)
    (hsigma : 0 < sigma)
    (hblock : Lnew - Lold ≤ base + dual / sigma)
    (hdual : dual ≤ E * (Ch * H + Cq * (Qold - Qnew) + Ce * P)) :
    (Lnew + E * Cq / sigma * Qnew) - (Lold + E * Cq / sigma * Qold) ≤
      base + E * Ch / sigma * H + E * Ce / sigma * P := by
  have hdiv := (div_le_div_iff_of_pos_right hsigma).2 hdual
  calc
    _ ≤ base + E * (Ch * H + Cq * (Qold - Qnew) + Ce * P) / sigma +
        E * Cq / sigma * (Qnew - Qold) := by linarith
    _ = _ := by ring

end

end Convergence.PreconditionedEnergy

#print axioms Convergence.PreconditionedEnergy.norm_sub_sq_le_two
#print axioms Convergence.PreconditionedEnergy.residual_bound_of_operator
#print axioms Convergence.PreconditionedEnergy.virtual_multiplier_identity
#print axioms Convergence.PreconditionedEnergy.increment_energy_raw
#print axioms Convergence.PreconditionedEnergy.residual_sq_bound
#print axioms Convergence.PreconditionedEnergy.absorption_ge_three_quarters
#print axioms Convergence.PreconditionedEnergy.increment_energy_absorbed
#print axioms Convergence.PreconditionedEnergy.increment_energy_bound
#print axioms Convergence.PreconditionedEnergy.parameter_incompatibility
#print axioms Convergence.PreconditionedEnergy.telescope_energy
#print axioms Convergence.PreconditionedEnergy.corrected_round_accounting
