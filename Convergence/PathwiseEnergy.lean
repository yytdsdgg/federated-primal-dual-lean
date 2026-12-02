import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pathwise energy accounting for the actual ambient multiplier update.

The weighted energy has a nonnegative squared-multiplier term and inherits a lower bound
from the client objectives. The remaining broadcast-to-endpoint objective gap is retained
throughout. The conditional inequalities below are not an oracle-complexity theorem.
Geometric projection estimates and the local KKT-to-descent argument remain analytic
interfaces; no manifold convergence or sampling distribution is postulated here.
-/

open scoped BigOperators InnerProductSpace

namespace Convergence.PathwiseEnergy

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual local augmented objective for fixed broadcast and old multiplier. -/
def localEnergy (F : V → ℝ) (sigma : ℝ) (s p z : V) : ℝ :=
  F z + ⟪p, z - s⟫_ℝ + sigma / 2 * ‖z - s‖ ^ 2

/-- Client objectives plus the positive squared-multiplier energy. -/
def roundEnergy {ι : Type*} (I : Finset ι) (alpha : ι → ℝ)
    (F : ι → V → ℝ) (w p : ι → V) (sigma : ℝ) : ℝ :=
  ∑ i ∈ I, alpha i * (F i (w i) + ‖p i‖ ^ 2 / (2 * sigma))

/-- Exact inner-product expansion for the unchanged ambient dual update. -/
theorem dual_square_increment (p r : V) (sigma : ℝ) (hsigma : 0 < sigma) :
    (‖p + sigma • r‖ ^ 2 - ‖p‖ ^ 2) / (2 * sigma) =
      ⟪p, r⟫_ℝ + sigma / 2 * ‖r‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hsigma]
  field_simp
  ring

/-- One client's endpoint and dual update give an exact energy identity. -/
theorem local_energy_identity (F : V → ℝ) (sigma : ℝ) (s p z old : V)
    (hsigma : 0 < sigma) :
    (F z + ‖p + sigma • (z - s)‖ ^ 2 / (2 * sigma)) -
      (F old + ‖p‖ ^ 2 / (2 * sigma)) =
    F s - F old + (localEnergy F sigma s p z - localEnergy F sigma s p s) := by
  have h := dual_square_increment p (z - s) sigma hsigma
  simp only [localEnergy, sub_self, inner_zero_right, norm_zero, zero_pow,
    mul_zero, add_zero]
  rw [sub_div] at h
  linarith

/-- Finite weighted round identity; the server gap is preserved rather than discarded. -/
theorem weighted_round_identity {ι : Type*} (I : Finset ι) (alpha : ι → ℝ)
    (F : ι → V → ℝ) (old p z : ι → V) (sigma : ℝ) (s : V)
    (hsigma : 0 < sigma) :
    roundEnergy I alpha F z (fun i => p i + sigma • (z i - s)) sigma -
      roundEnergy I alpha F old p sigma =
    ((∑ i ∈ I, alpha i * F i s) - (∑ i ∈ I, alpha i * F i (old i))) +
      ∑ i ∈ I, alpha i *
        (localEnergy (F i) sigma s (p i) (z i) -
          localEnergy (F i) sigma s (p i) s) := by
  calc
    _ = ∑ i ∈ I, alpha i *
        ((F i (z i) + ‖p i + sigma • (z i - s)‖ ^ 2 / (2 * sigma)) -
          (F i (old i) + ‖p i‖ ^ 2 / (2 * sigma))) := by
      simp only [roundEnergy, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ i ∈ I, alpha i *
        (F i s - F i (old i) +
          (localEnergy (F i) sigma s (p i) (z i) -
            localEnergy (F i) sigma s (p i) s)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [local_energy_identity (F i) sigma s (p i) (z i) (old i) hsigma]
    _ = _ := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

omit [InnerProductSpace ℝ V] in
/-- Objective lower bounds give an energy lower bound without any multiplier bound. -/
theorem weighted_energy_lower_bound {ι : Type*} (I : Finset ι) (alpha lower : ι → ℝ)
    (F : ι → V → ℝ) (w p : ι → V) (sigma : ℝ) (hsigma : 0 < sigma)
    (halpha : ∀ i ∈ I, 0 ≤ alpha i) (hlower : ∀ i ∈ I, lower i ≤ F i (w i)) :
    (∑ i ∈ I, alpha i * lower i) ≤ roundEnergy I alpha F w p sigma := by
  unfold roundEnergy
  apply Finset.sum_le_sum
  intro i hi
  have hpos : 0 ≤ ‖p i‖ ^ 2 / (2 * sigma) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith [hlower i hi]) (halpha i hi)

/-- Transfer proved local decreases to the true weighted round, retaining the server gap.
The `hlocal` interface is a local-block estimate, not the desired global descent. -/
theorem conditional_round_bound {ι : Type*} (I : Finset ι) (alpha : ι → ℝ)
    (F : ι → V → ℝ) (old p z : ι → V) (sigma a : ℝ) (s : V)
    (S budget : ι → ℝ) (hsigma : 0 < sigma) (halpha : ∀ i ∈ I, 0 ≤ alpha i)
    (hlocal : ∀ i ∈ I,
      localEnergy (F i) sigma s (p i) (z i) - localEnergy (F i) sigma s (p i) s ≤
        -(a / 2) * S i + budget i) :
    roundEnergy I alpha F z (fun i => p i + sigma • (z i - s)) sigma -
      roundEnergy I alpha F old p sigma ≤
    ((∑ i ∈ I, alpha i * F i s) - (∑ i ∈ I, alpha i * F i (old i))) +
      ∑ i ∈ I, alpha i * (-(a / 2) * S i + budget i) := by
  rw [weighted_round_identity I alpha F old p z sigma s hsigma]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hlocal i hi) (halpha i hi)

/-- Conditional finite-horizon accounting leaves every broadcast gap and batch budget.
There is no assumption that the gap is negative, summable, or an oracle residual. -/
theorem conditional_finite_budget (energy R S budget : ℕ → ℝ) (a : ℝ) (N : ℕ)
    (hstep : ∀ k < N,
      energy (k + 1) - energy k ≤ R k - a / 2 * S k + budget k) :
    a / 2 * ∑ k ∈ Finset.range N, S k ≤
      energy 0 - energy N + (∑ k ∈ Finset.range N, R k) +
        ∑ k ∈ Finset.range N, budget k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self N)))
    have hlast := hstep N (Nat.lt_succ_self N)
    simp only [Finset.sum_range_succ]
    linarith

end

end Convergence.PathwiseEnergy

#print axioms Convergence.PathwiseEnergy.dual_square_increment
#print axioms Convergence.PathwiseEnergy.local_energy_identity
#print axioms Convergence.PathwiseEnergy.weighted_round_identity
#print axioms Convergence.PathwiseEnergy.weighted_energy_lower_bound
#print axioms Convergence.PathwiseEnergy.conditional_round_bound
#print axioms Convergence.PathwiseEnergy.conditional_finite_budget
