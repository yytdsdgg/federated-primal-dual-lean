import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local nonlinear bootstrap for the current composite algorithm

The geometric construction of the chart and its two Taylor bounds remains a
handwritten obligation. This file verifies the bootstrap from *local* bounds:
the bounds may be applied only after the iterates are shown to lie in the box.
In particular, global contraction is not an input hypothesis.
-/

namespace Convergence.CurrentBootstrap

open Filter
open scoped Topology

/-- The finite accumulated quadratic-drift budget. -/
noncomputable def budget (ρ K a₀ b₀ : ℝ) (n : ℕ) : ℝ :=
  b₀ + K * a₀ ^ 2 * (1 - (ρ ^ 2) ^ n) / (1 - ρ ^ 2)

theorem denominator_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    0 < 1 - ρ ^ 2 := by
  nlinarith

theorem budget_zero (ρ K a₀ b₀ : ℝ) : budget ρ K a₀ b₀ 0 = b₀ := by
  simp [budget]

theorem budget_step {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (K a₀ b₀ : ℝ) (n : ℕ) :
    budget ρ K a₀ b₀ (n + 1) =
      budget ρ K a₀ b₀ n + K * (ρ ^ n * a₀) ^ 2 := by
  have hd : 1 - ρ ^ 2 ≠ 0 := ne_of_gt (denominator_pos hρ₀ hρ₁)
  have hp : (ρ ^ 2) ^ n = (ρ ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  unfold budget
  rw [pow_succ (ρ ^ 2) n, hp]
  field_simp [hd]
  ring

theorem budget_bound {ρ K a₀ b₀ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hK : 0 ≤ K) (n : ℕ) :
    budget ρ K a₀ b₀ n ≤ b₀ + K * a₀ ^ 2 / (1 - ρ ^ 2) := by
  have hd := denominator_pos hρ₀ hρ₁
  have hp : 0 ≤ (ρ ^ 2) ^ n := pow_nonneg (sq_nonneg ρ) n
  have hKa : 0 ≤ K * a₀ ^ 2 := mul_nonneg hK (sq_nonneg a₀)
  unfold budget
  apply add_le_add_left
  exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hd)

/-- Staying in the box and geometric decrease are proved simultaneously.

`ha_step` and `hb_step` are local Taylor estimates supplied by the manifold
calculation. No boundedness or convergence of the generated iterates is assumed.
-/
theorem local_bootstrap
    (a b : ℕ → ℝ) (c C K ρ r : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (ha₀ : a 0 ≤ r) (hb₀ : b 0 ≤ r)
    (hmargin : c + C * (r + 3 * r / 2) ≤ ρ)
    (hbudget : K * a 0 ^ 2 / (1 - ρ ^ 2) ≤ r / 2)
    (ha_step : ∀ n, a n ≤ r → b n ≤ 3 * r / 2 →
      a (n + 1) ≤ (c + C * (a n + b n)) * a n)
    (hb_step : ∀ n, a n ≤ r → b n ≤ 3 * r / 2 →
      b (n + 1) ≤ b n + K * a n ^ 2) :
    ∀ n, a n ≤ ρ ^ n * a 0 ∧ b n ≤ budget ρ K (a 0) (b 0) n := by
  intro n
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    have hp : ρ ^ n ≤ 1 := pow_le_one₀ hρ₀ (le_of_lt hρ₁)
    have han : a n ≤ r := by
      calc
        a n ≤ ρ ^ n * a 0 := ih.1
        _ ≤ 1 * a 0 := mul_le_mul_of_nonneg_right hp (ha 0)
        _ ≤ r := by simpa using ha₀
    have hbn : b n ≤ 3 * r / 2 := by
      have hbound := budget_bound (a₀ := a 0) (b₀ := b 0) hρ₀ hρ₁ hK n
      linarith [ih.2]
    have hcoef : c + C * (a n + b n) ≤ ρ := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add han hbn) hC
      linarith
    constructor
    · calc
        a (n + 1) ≤ (c + C * (a n + b n)) * a n := ha_step n han hbn
        _ ≤ ρ * a n := mul_le_mul_of_nonneg_right hcoef (ha n)
        _ ≤ ρ * (ρ ^ n * a 0) := mul_le_mul_of_nonneg_left ih.1 hρ₀
        _ = ρ ^ (n + 1) * a 0 := by rw [pow_succ]; ring
    · have hsquare : a n ^ 2 ≤ (ρ ^ n * a 0) ^ 2 := by
        nlinarith [ih.1, ha n, mul_nonneg (pow_nonneg hρ₀ n) (ha 0)]
      calc
        b (n + 1) ≤ b n + K * a n ^ 2 := hb_step n han hbn
        _ ≤ budget ρ K (a 0) (b 0) n + K * (ρ ^ n * a 0) ^ 2 :=
          add_le_add ih.2 (mul_le_mul_of_nonneg_left hsquare hK)
        _ = budget ρ K (a 0) (b 0) (n + 1) :=
          (budget_step hρ₀ hρ₁ K (a 0) (b 0) n).symm

/-- The explicit budget entails the uniform normal-coordinate bound. -/
theorem uniform_normal_bound {b : ℕ → ℝ} {ρ K a₀ r : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hK : 0 ≤ K)
    (hb₀ : b 0 ≤ r) (hbudget : K * a₀ ^ 2 / (1 - ρ ^ 2) ≤ r / 2)
    (hb : ∀ n, b n ≤ budget ρ K a₀ (b 0) n) :
    ∀ n, b n ≤ 3 * r / 2 := by
  intro n
  have hd := budget_bound (a₀ := a₀) (b₀ := b 0) hρ₀ hρ₁ hK n
  linarith [hb n]

/-- The radius choices used in the manuscript imply the scalar safety margin. -/
theorem manuscript_margin {c C δ r : ℝ}
    (hC : 0 < C) (hδ : 0 ≤ δ) (hr : r ≤ δ / (4 * C)) :
    c + C * (r + 3 * r / 2) ≤ c + δ := by
  have hδr : r * (4 * C) ≤ δ := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp hr
  linarith

/-- The shrinking tangent coordinates actually tend to zero. -/
theorem geometric_bound_tends_zero {a : ℕ → ℝ} {ρ a₀ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (ha : ∀ n, 0 ≤ a n) (hbound : ∀ n, a n ≤ ρ ^ n * a₀) :
    Tendsto a atTop (𝓝 0) := by
  apply squeeze_zero ha hbound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const a₀

/-- Squaring the local contraction gives a summable quadratic majorant. -/
theorem quadratic_drift_majorant {a : ℕ → ℝ} {ρ a₀ K : ℝ}
    (hK : 0 ≤ K)
    (ha : ∀ n, 0 ≤ a n) (hbound : ∀ n, a n ≤ ρ ^ n * a₀) (n : ℕ) :
    K * a n ^ 2 ≤ (K * a₀ ^ 2) * (ρ ^ 2) ^ n := by
  have hs : a n ^ 2 ≤ (ρ ^ n * a₀) ^ 2 := by
    nlinarith [hbound n, ha n]
  calc
    K * a n ^ 2 ≤ K * (ρ ^ n * a₀) ^ 2 := mul_le_mul_of_nonneg_left hs hK
    _ = (K * a₀ ^ 2) * (ρ ^ 2) ^ n := by
      have hp : (ρ ^ 2) ^ n = (ρ ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
      rw [hp, mul_pow]
      ring

/-- The total squared tangent-coordinate error is finite. -/
theorem squared_error_summable {a : ℕ → ℝ} {ρ a₀ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (ha : ∀ n, 0 ≤ a n) (hbound : ∀ n, a n ≤ ρ ^ n * a₀) :
    Summable (fun n => a n ^ 2) := by
  have hs : Summable (fun n : ℕ => (a₀ ^ 2) * (ρ ^ 2) ^ n) := by
    apply Summable.mul_left
    apply summable_geometric_of_abs_lt_one
    rw [abs_of_nonneg (sq_nonneg ρ)]
    linarith [denominator_pos hρ₀ hρ₁]
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg (a n)) _ hs
  intro n
  simpa using quadratic_drift_majorant (zero_le_one : (0 : ℝ) ≤ 1) ha hbound n

/-- A normal-coordinate trajectory with quadratic increments has a limit,
with the explicit geometric tail used in the paper. Completeness, not any
assumed normal convergence, supplies the limit. -/
theorem normal_limit_and_tail
    {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (v : ℕ → V) {a : ℕ → ℝ} {ρ a₀ K : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hK : 0 ≤ K)
    (ha : ∀ n, 0 ≤ a n) (hbound : ∀ n, a n ≤ ρ ^ n * a₀)
    (hstep : ∀ n, ‖v (n + 1) - v n‖ ≤ K * a n ^ 2) :
    ∃ vLim, Tendsto v atTop (𝓝 vLim) ∧
      ∀ n, ‖v n - vLim‖ ≤ (K * a₀ ^ 2) * (ρ ^ 2) ^ n / (1 - ρ ^ 2) := by
  have hρsq : ρ ^ 2 < 1 := by linarith [denominator_pos hρ₀ hρ₁]
  have hd : ∀ n, dist (v n) (v (n + 1)) ≤ (K * a₀ ^ 2) * (ρ ^ 2) ^ n := by
    intro n
    rw [dist_eq_norm, norm_sub_rev]
    exact (hstep n).trans (quadratic_drift_majorant hK ha hbound n)
  obtain ⟨vLim, hvLim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (ρ ^ 2) (K * a₀ ^ 2) hρsq hd)
  refine ⟨vLim, hvLim, ?_⟩
  intro n
  simpa [dist_eq_norm] using
    dist_le_of_le_geometric_of_tendsto (ρ ^ 2) (K * a₀ ^ 2) hρsq hd hvLim n

#print axioms denominator_pos
#print axioms budget_zero
#print axioms budget_step
#print axioms budget_bound
#print axioms local_bootstrap
#print axioms uniform_normal_bound
#print axioms manuscript_margin
#print axioms geometric_bound_tends_zero
#print axioms quadratic_drift_majorant
#print axioms squared_error_summable
#print axioms normal_limit_and_tail

end Convergence.CurrentBootstrap
