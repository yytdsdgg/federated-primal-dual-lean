import Convergence.PreconditionedEnergy

namespace Convergence.PenaltyGrowth

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Changing both the reference multiplier and its quadratic weight. -/
theorem tracking_square (u v : V) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ‖u - v‖ ^ 2 / (2 * b) - ‖u‖ ^ 2 / (2 * a) =
      -((b - a) / (2 * a * b)) * ‖u + (a / (b - a)) • v‖ ^ 2
        + ‖v‖ ^ 2 / (2 * (b - a)) := by
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos ha hba)]
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hba]
  ring

theorem tracking_bound (u v : V) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ‖u - v‖ ^ 2 / (2 * b) - ‖u‖ ^ 2 / (2 * a) ≤ ‖v‖ ^ 2 / (2 * (b - a)) := by
  rw [tracking_square u v ha hab]
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  have hc : 0 ≤ (b - a) / (2 * a * b) := by positivity
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))

/-- A single client's share of the comparison-multiplier cost.
The geometric Lipschitz estimate enters as the explicit premise on the displacement. -/
theorem tracking_budget (u v : V) {σ δ L p η ν : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hv : ‖v‖ ^ 2 ≤ L ^ 2 * p ^ 2) (hL : L ^ 2 ≤ 2 * η * ν * δ) :
    ‖u - v‖ ^ 2 / (2 * (σ + δ / σ)) - ‖u‖ ^ 2 / (2 * σ) ≤ η * ν * σ * p ^ 2 := by
  have hinc := div_pos hδ hσ
  have hab : σ < σ + δ / σ := by linarith
  apply (tracking_bound u v hσ hab).trans
  rw [add_sub_cancel_left]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (δ / σ))).mpr
  calc
    ‖v‖ ^ 2 ≤ L ^ 2 * p ^ 2 := hv
    _ ≤ (2 * η * ν * δ) * p ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    _ = η * ν * σ * p ^ 2 * (2 * (δ / σ)) := by
      field_simp [ne_of_gt hσ]
      ring

theorem penalty_squared_increment {σ δ : ℝ} (hσ : 0 < σ) :
    (σ + δ / σ) ^ 2 - σ ^ 2 = 2 * δ + δ ^ 2 / σ ^ 2 := by
  field_simp [ne_of_gt hσ]
  ring

theorem divisor_update {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    σ / (σ ^ 2 / (σ ^ 2 + δ)) = σ + δ / σ := by
  have hden : 0 < σ ^ 2 + δ := by positivity
  field_simp [ne_of_gt hσ, ne_of_gt hden]
  ring

theorem divisor_interval {σ δ : ℝ} (hδ : 0 < δ) (hstart : 3 * δ < σ ^ 2) :
    3 / 4 < σ ^ 2 / (σ ^ 2 + δ) ∧ σ ^ 2 / (σ ^ 2 + δ) < 1 := by
  have hden : 0 < σ ^ 2 + δ := by positivity
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith
  · apply (div_lt_iff₀ hden).mpr
    linarith

/-- The endpoint three quarters is attained when the initial squared penalty equals
three times the growth parameter. -/
theorem divisor_interval_closed {σ δ : ℝ} (hδ : 0 < δ) (hstart : 3 * δ ≤ σ ^ 2) :
    3 / 4 ≤ σ ^ 2 / (σ ^ 2 + δ) ∧ σ ^ 2 / (σ ^ 2 + δ) < 1 := by
  have hden : 0 < σ ^ 2 + δ := by positivity
  exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩

/-- Finite-round bounds on the squared penalty for the recurrence in Algorithm 3.1. -/
theorem squared_growth (σ : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hzero : 0 < σ 0)
    (hstep : ∀ n, σ (n + 1) = σ n + δ / σ n) (n : ℕ) :
    σ 0 ^ 2 + n * (2 * δ) ≤ σ n ^ 2 ∧
    σ n ^ 2 ≤ σ 0 ^ 2 + n * (2 * δ + δ ^ 2 / σ 0 ^ 2) := by
  have hbase (k : ℕ) : σ 0 ≤ σ k := by
    induction k with
    | zero => exact le_rfl
    | succ i hi =>
      rw [hstep]
      exact hi.trans (le_add_of_nonneg_right (div_pos hδ (hzero.trans_le hi)).le)
  induction n with
  | zero => simp
  | succ n ih =>
    have hσ := hzero.trans_le (hbase n)
    have hincr := penalty_squared_increment (δ := δ) hσ
    rw [← hstep n] at hincr
    have hsquares : σ 0 ^ 2 ≤ σ n ^ 2 := by
      gcongr
      exact hbase n
    have hup := div_le_div_of_nonneg_left (sq_nonneg δ) (sq_pos_of_pos hzero) hsquares
    have hlo : 0 ≤ δ ^ 2 / σ n ^ 2 := by positivity
    rw [Nat.cast_succ]
    constructor <;> nlinarith [ih.1, ih.2]

end Convergence.PenaltyGrowth
