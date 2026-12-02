import Mathlib.Algebra.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Convergence.CurrentBootstrap

/-!
Additively perturbed contraction certificates.

These results prove the finite-time and finite-oracle consequences of the explicitly
stated scalar recurrence. The derivation of that recurrence from the actual manifold
algorithm belongs to the accompanying mathematical proof, not to this module.
-/

open scoped BigOperators

namespace Convergence.RobustRecurrence

noncomputable section

/-- A finite geometric sum has a uniform bound in the contraction region. -/
theorem geometric_sum_bound (rho : ℝ) (hrho : 0 ≤ rho) (hlt : rho < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, rho ^ k ≤ 1 / (1 - rho) := by
  have hidentity := geom_sum_mul_add (rho - 1) N
  simp only [sub_add_cancel] at hidentity
  have hpow := pow_nonneg hrho N
  apply (le_div_iff₀ (by linarith : 0 < 1 - rho)).2
  nlinarith only [hidentity, hpow]

/-- Uniform pointwise perturbation bound for the actual nonnegative energy norm. -/
theorem contraction_with_floor (a : ℕ → ℝ) (rho eta : ℝ)
    (hrho : 0 ≤ rho) (hlt : rho < 1) (heta : 0 ≤ eta)
    (hstep : ∀ n, a (n + 1) ≤ rho * a n + eta) (N : ℕ) :
    a N ≤ rho ^ N * a 0 + eta / (1 - rho) := by
  have hd : 0 < 1 - rho := by linarith
  have hfloor : 0 ≤ eta / (1 - rho) := div_nonneg heta hd.le
  induction N with
  | zero =>
    simpa only [pow_zero, one_mul] using
      (le_add_of_nonneg_right hfloor : a 0 ≤ a 0 + eta / (1 - rho))
  | succ N ih =>
    calc
      a (N + 1) ≤ rho * a N + eta := hstep N
      _ ≤ rho * (rho ^ N * a 0 + eta / (1 - rho)) + eta := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih hrho) eta
      _ = rho ^ (N + 1) * a 0 + eta / (1 - rho) := by
        rw [pow_succ]
        field_simp
        ring

/-- Squaring costs a factor two, without assuming that the perturbation is unbiased. -/
theorem squared_contraction_with_floor (a : ℕ → ℝ) (rho eta : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hrho : 0 ≤ rho) (hlt : rho < 1) (heta : 0 ≤ eta)
    (hstep : ∀ n, a (n + 1) ≤ rho * a n + eta) (N : ℕ) :
    (a N) ^ 2 ≤ 2 * (rho ^ 2) ^ N * (a 0) ^ 2 +
      2 * (eta / (1 - rho)) ^ 2 := by
  have h := contraction_with_floor a rho eta hrho hlt heta hstep N
  have hnonneg := ha N
  have hfirst : 0 ≤ rho ^ N * a 0 := mul_nonneg (pow_nonneg hrho N) (ha 0)
  have hfloor : 0 ≤ eta / (1 - rho) := div_nonneg heta (by linarith)
  have heq : (rho ^ N) ^ 2 = (rho ^ 2) ^ N := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm N 2]
  calc
    (a N) ^ 2 ≤ 2 * (rho ^ N * a 0) ^ 2 + 2 * (eta / (1 - rho)) ^ 2 := by
      nlinarith [sq_nonneg (rho ^ N * a 0 - eta / (1 - rho))]
    _ = _ := by rw [mul_pow, heq]; ring

/-- Average squared energy: a transient of order 1/N plus an explicit nonzero floor. -/
theorem mean_square_bound (a : ℕ → ℝ) (rho eta : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hrho : 0 ≤ rho) (hlt : rho < 1) (heta : 0 ≤ eta)
    (hstep : ∀ n, a (n + 1) ≤ rho * a n + eta) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, (a k) ^ 2) / (N : ℝ) ≤
      2 * (a 0) ^ 2 / ((N : ℝ) * (1 - rho ^ 2)) +
        2 * eta ^ 2 / (1 - rho) ^ 2 := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hrho2 : rho ^ 2 < 1 := by nlinarith
  have hgeom := geometric_sum_bound (rho ^ 2) (sq_nonneg rho) hrho2 N
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range N) =>
    squared_contraction_with_floor a rho eta ha hrho hlt heta hstep k)
  have hscaled := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 * (a 0) ^ 2)
  have hsumform :
      ∑ k ∈ Finset.range N,
        (2 * (rho ^ 2) ^ k * (a 0) ^ 2 + 2 * (eta / (1 - rho)) ^ 2) =
      2 * (a 0) ^ 2 * (∑ k ∈ Finset.range N, (rho ^ 2) ^ k) +
        (N : ℝ) * (2 * (eta / (1 - rho)) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hsumform] at hsum
  apply (div_le_iff₀ hNreal).2
  have heq :
      (2 * (a 0) ^ 2 / ((N : ℝ) * (1 - rho ^ 2)) +
        2 * eta ^ 2 / (1 - rho) ^ 2) * (N : ℝ) =
      2 * (a 0) ^ 2 * (1 / (1 - rho ^ 2)) +
        (N : ℝ) * (2 * (eta / (1 - rho)) ^ 2) := by
    have hd : 1 - rho ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hd2 : 1 - rho ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hrho2)
    field_simp [hd, hd2, ne_of_gt hNreal]
    ring
  rw [heq]
  linarith

/-- The same contraction gives a one-step squared-energy drift inequality. -/
theorem squared_energy_drift (a anew rho eta : ℝ) (_ha : 0 ≤ a) (hanew : 0 ≤ anew)
    (hrho : 0 ≤ rho) (hlt : rho < 1) (_heta : 0 ≤ eta)
    (hstep : anew ≤ rho * a + eta) :
    anew ^ 2 ≤ rho * a ^ 2 + eta ^ 2 / (1 - rho) := by
  have hd : 0 < 1 - rho := by linarith
  have hsquare : anew ^ 2 ≤ (rho * a + eta) ^ 2 := by nlinarith
  have hyoung : (rho * a + eta) ^ 2 ≤ rho * a ^ 2 + eta ^ 2 / (1 - rho) := by
    have hidentity : (rho * a ^ 2 + eta ^ 2 / (1 - rho) -
        (rho * a + eta) ^ 2) * (1 - rho) =
        rho * ((1 - rho) * a - eta) ^ 2 := by
      field_simp
      ring
    have hpos := mul_nonneg hrho (sq_nonneg ((1 - rho) * a - eta))
    nlinarith only [hidentity, hpos, hd]
  exact hsquare.trans hyoung

/-- Oracle conversion for a proved A/N + floor bound; epsilon denotes the squared-residual
excess target. This theorem does not derive an algorithmic bound on its own. -/
theorem oracle_budget (value transient floor eps N : ℝ)
    (hN : 0 < N) (_heps : 0 < eps)
    (hbound : value ≤ transient / N + floor) (hbudget : transient ≤ N * eps) :
    value ≤ floor + eps := by
  have h : transient / N ≤ eps := (div_le_iff₀ hN).2 (by linarith only [hbudget])
  linarith

/-- A recurrence proved only inside a region may be used after an actual invariance
induction. This avoids assuming global availability of the local estimate. -/
theorem local_invariant_region (a : ℕ → ℝ) (rho eta R : ℝ)
    (hrho : 0 ≤ rho) (hinit : a 0 ≤ R) (hbudget : eta ≤ (1 - rho) * R)
    (hstep : ∀ n, a n ≤ R → a (n + 1) ≤ rho * a n + eta) :
    ∀ n, a n ≤ R := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    have hnext := hstep n ih
    have hscaled := mul_le_mul_of_nonneg_left ih hrho
    nlinarith only [hnext, hscaled, hbudget]

/-- The finite-time floor bound follows from local estimates plus proved invariance. -/
theorem local_contraction_with_floor (a : ℕ → ℝ) (rho eta R : ℝ)
    (hrho : 0 ≤ rho) (hlt : rho < 1) (heta : 0 ≤ eta)
    (hinit : a 0 ≤ R) (hbudget : eta ≤ (1 - rho) * R)
    (hstep : ∀ n, a n ≤ R → a (n + 1) ≤ rho * a n + eta) (N : ℕ) :
    a N ≤ rho ^ N * a 0 + eta / (1 - rho) := by
  have hinv := local_invariant_region a rho eta R hrho hinit hbudget hstep
  exact contraction_with_floor a rho eta hrho hlt heta (fun n => hstep n (hinv n)) N

/-- Exact stationarity's scalar component: zero perturbation gives a genuine limit,
not only a liminf statement. The algorithm-to-energy bridge is separate. -/
theorem zero_perturbation_tends_zero (a : ℕ → ℝ) (rho : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hrho : 0 ≤ rho) (hlt : rho < 1)
    (hstep : ∀ n, a (n + 1) ≤ rho * a n) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  apply Convergence.CurrentBootstrap.geometric_bound_tends_zero hrho hlt ha
  intro n
  have hbound := contraction_with_floor a rho 0 hrho hlt (by rfl)
    (fun k => by simpa using hstep k) n
  simpa using hbound

end

end Convergence.RobustRecurrence

#print axioms Convergence.RobustRecurrence.geometric_sum_bound
#print axioms Convergence.RobustRecurrence.contraction_with_floor
#print axioms Convergence.RobustRecurrence.squared_contraction_with_floor
#print axioms Convergence.RobustRecurrence.mean_square_bound
#print axioms Convergence.RobustRecurrence.squared_energy_drift
#print axioms Convergence.RobustRecurrence.oracle_budget
#print axioms Convergence.RobustRecurrence.local_invariant_region
#print axioms Convergence.RobustRecurrence.local_contraction_with_floor
#print axioms Convergence.RobustRecurrence.zero_perturbation_tends_zero
