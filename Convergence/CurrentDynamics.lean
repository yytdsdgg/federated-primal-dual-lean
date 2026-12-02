import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Exact scalar dynamics of the current local-then-server algorithm on the identified patch.
The geometric reduction to this patch is not asserted in this module. The quadratic energy,
actual scaled multiplier messages, and copy-attack trajectories are proved algebraically.
-/

noncomputable section

namespace Convergence.CurrentDynamics

def rate (r : ℝ) : ℝ := (1 + r) / 2

def primalStep (r x p : ℝ) : ℝ := r * x + r * p

def dualStep (r x p : ℝ) : ℝ := -(1 - r) / 2 * x + rate r * p

def energy (r x p : ℝ) : ℝ := x ^ 2 - x * p + 2 * r / (1 - r) * p ^ 2

/-- The determinant of the concrete two-by-two matrix Q in S13 and C13. -/
theorem energy_determinant (r : ℝ) (hr : r ≠ 1) :
    2 * r / (1 - r) - (1 / 2 : ℝ) ^ 2 = (9 * r - 1) / (4 * (1 - r)) := by
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

/-- A square completion for the concrete Q form, with no positive-definiteness assumed. -/
theorem energy_square_completion (r x p : ℝ) (hr : r ≠ 1) :
    energy r x p = (x - p / 2) ^ 2 + (9 * r - 1) / (4 * (1 - r)) * p ^ 2 := by
  unfold energy
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

theorem energy_nonneg (r x p : ℝ) (hlow : 1 / 9 < r) (hhigh : r < 1) :
    0 ≤ energy r x p := by
  rw [energy_square_completion r x p (ne_of_lt hhigh)]
  have hcoef : 0 < (9 * r - 1) / (4 * (1 - r)) := by
    apply div_pos <;> nlinarith
  positivity

/-- Strict positivity on every nonzero coordinate pair, proving Q is positive definite. -/
theorem energy_pos (r x p : ℝ) (hlow : 1 / 9 < r) (hhigh : r < 1)
    (hpair : x ≠ 0 ∨ p ≠ 0) : 0 < energy r x p := by
  by_cases hp : p = 0
  · have hx : x ≠ 0 := hpair.resolve_right (not_not.mpr hp)
    simp only [energy, hp, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact sq_pos_of_ne_zero hx
  · rw [energy_square_completion r x p (ne_of_lt hhigh)]
    have hcoef : 0 < (9 * r - 1) / (4 * (1 - r)) := by
      apply div_pos <;> nlinarith
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    nlinarith [sq_nonneg (x - p / 2), mul_pos hcoef hp2]

/-- The actual scalar form of Mᵀ Q M = r Q, S14 and C14 before the disagreement term. -/
theorem energy_exact_step (r x p : ℝ) (hr : r ≠ 1) :
    energy r (primalStep r x p) (dualStep r x p) = r * energy r x p := by
  unfold energy primalStep dualStep rate
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

/-- The cross term and the input square are retained exactly, as in S15. -/
theorem energy_input_step (r x p e : ℝ) (hr : r ≠ 1) :
    energy r (primalStep r x p + e) (dualStep r x p) =
      r * energy r x p +
        2 * e * ((1 + 3 * r) / 4 * x + (3 * r - 1) / 4 * p) + e ^ 2 := by
  unfold energy primalStep dualStep rate
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

theorem rate_square_gap (r : ℝ) : (rate r) ^ 2 - r = (1 - r) ^ 2 / 4 := by
  unfold rate
  ring

/-- Adding the actual disagreement multiplier c²D gives the full clean energy bound S16. -/
theorem full_energy_contraction (r x p D : ℝ) (hlow : 1 / 9 < r) (hhigh : r < 1) :
    energy r (primalStep r x p) (dualStep r x p) + (rate r) ^ 2 * D ≤
      (rate r) ^ 2 * (energy r x p + D) := by
  rw [energy_exact_step r x p (ne_of_lt hhigh)]
  have hgap : 0 ≤ (rate r) ^ 2 - r := by
    rw [rate_square_gap]
    positivity
  have hprod := mul_nonneg hgap (energy_nonneg r x p hlow hhigh)
  nlinarith

theorem rate_pos (r : ℝ) (hr : 0 < r) : 0 < rate r := by
  unfold rate
  linarith

theorem rate_lt_one (r : ℝ) (hr : r < 1) : rate r < 1 := by
  unfold rate
  linarith

/-- More local steps decrease c_E when q is fixed in (0,1); no cost claim is assumed. -/
theorem local_steps_rate_strict (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (E F : ℕ) (hEF : E < F) : rate (q ^ F) < rate (q ^ E) := by
  have hp := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hEF
  unfold rate
  linarith

/-- A common additive proof margin preserves strict progress across the finite E window. -/
theorem local_steps_margin_strict (q δ : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (E F : ℕ) (hEF : E < F) : rate (q ^ F) + δ < rate (q ^ E) + δ := by
  exact add_lt_add_right (local_steps_rate_strict q hq0 hq1 E F hEF) δ

/-- Testing q^Emax > 1/9 ensures the positive-energy window for every 1 ≤ E ≤ Emax. -/
theorem finite_energy_window (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (E Emax : ℕ) (hE1 : 1 ≤ E) (hEmax : E ≤ Emax)
    (hwindow : 1 / 9 < q ^ Emax) : 1 / 9 < q ^ E ∧ q ^ E < 1 := by
  have hlower : q ^ Emax ≤ q ^ E :=
    pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hEmax
  have hupper : q ^ E ≤ q := by
    simpa using pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hE1
  exact ⟨lt_of_lt_of_le hwindow hlower, lt_of_le_of_lt hupper hq1⟩

/-- Exact endpoint with curvature a = σ; pi and b are already divided by σ. -/
def endpoint (r b x pi : ℝ) : ℝ := x - (1 - r) / 2 * (x + pi + b)

/-- A scalar local sweep resets to x and holds the shifted old multiplier p fixed. -/
def localOrbit (q x p : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => q * localOrbit q x p n + (1 - q) / 2 * (x - p)

theorem local_orbit_closed_form (q x p : ℝ) (E : ℕ) :
    localOrbit q x p E = x - (1 - q ^ E) / 2 * (x + p) := by
  induction E with
  | zero => simp [localOrbit]
  | succ E ih =>
    rw [localOrbit, ih, pow_succ]
    ring

/-- Thus the endpoint used below really is the result of E reset local steps. -/
theorem endpoint_from_local_sweep (q b x pi : ℝ) (E : ℕ) :
    localOrbit q x (pi + b) E = endpoint (q ^ E) b x pi := by
  rw [local_orbit_closed_form]
  unfold endpoint
  ring

def multiplier (r b x pi : ℝ) : ℝ := pi + endpoint r b x pi - x

/-- The actual message is endpoint displacement plus the NEW scaled multiplier. -/
def message (r b x pi : ℝ) : ℝ := endpoint r b x pi - x + multiplier r b x pi

theorem message_expansion (r b x pi : ℝ) :
    message r b x pi = -(1 - r) * x + r * pi - (1 - r) * b := by
  unfold message multiplier endpoint
  ring

structure CopyState where
  x : ℝ
  pi1 : ℝ
  pi2 : ℝ

theorem CopyState.ext {s t : CopyState} (hx : s.x = t.x)
    (hpi1 : s.pi1 = t.pi1) (hpi2 : s.pi2 = t.pi2) : s = t := by
  cases s
  cases t
  dsimp at *
  cases hx
  cases hpi1
  cases hpi2
  rfl

/-- Two honest offsets are +d and -d; the malicious report copies honest client 2. -/
def copyStep (r d : ℝ) (s : CopyState) : CopyState where
  x := s.x + message r (-d) s.x s.pi2
  pi1 := multiplier r d s.x s.pi1
  pi2 := multiplier r (-d) s.x s.pi2

/-- The prescribed initialization is zero for BOTH actual scaled multipliers. -/
def copyOrbit (r d start : ℝ) : ℕ → CopyState
  | 0 => ⟨start, 0, 0⟩
  | n + 1 => copyStep r d (copyOrbit r d start n)

def freeOrbit (r start : ℝ) : ℕ → ℝ × ℝ
  | 0 => (start, 0)
  | n + 1 =>
    (primalStep r (freeOrbit r start n).1 (freeOrbit r start n).2,
      dualStep r (freeOrbit r start n).1 (freeOrbit r start n).2)

/-- The affine shift underlying the complete attacked trajectory S27. -/
theorem copy_step_shift (r d h p t : ℝ) :
    copyStep r d ⟨d + h, p - 2 * d * (1 - t), p⟩ =
      ⟨d + primalStep r h p,
        dualStep r h p - 2 * d * (1 - rate r * t), dualStep r h p⟩ := by
  apply CopyState.ext <;> dsimp [copyStep, message, multiplier, endpoint,
    primalStep, dualStep, rate] <;> ring

/-- Full induction from the actual zero-dual initialization, for arbitrary initial primal point. -/
theorem copy_orbit_closed_form (r d start : ℝ) (n : ℕ) :
    copyOrbit r d start n =
      ⟨d + (freeOrbit r (start - d) n).1,
        (freeOrbit r (start - d) n).2 - 2 * d * (1 - (rate r) ^ n),
        (freeOrbit r (start - d) n).2⟩ := by
  induction n with
  | zero =>
    simp only [copyOrbit, freeOrbit, pow_zero]
    apply CopyState.ext <;> dsimp <;> ring
  | succ n ih =>
    rw [copyOrbit, ih, copy_step_shift]
    simp only [freeOrbit, pow_succ]
    congr 1
    ring

theorem free_orbit_zero (r : ℝ) (n : ℕ) : freeOrbit r 0 n = (0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [freeOrbit, ih, primalStep, dualStep]

/-- Starting at d gives a permanently nonstationary server, while the duals start at zero. -/
theorem copy_orbit_constant_server (r d : ℝ) (n : ℕ) :
    copyOrbit r d d n = ⟨d, -2 * d * (1 - (rate r) ^ n), 0⟩ := by
  rw [copy_orbit_closed_form]
  simp [free_orbit_zero]

theorem copy_initial_duals (r d start : ℝ) :
    (copyOrbit r d start 0).pi1 = 0 ∧ (copyOrbit r d start 0).pi2 = 0 := by
  exact ⟨rfl, rfl⟩

/-- In this model the true squared stationarity diagnostic is σ² x². -/
theorem copy_stationarity_floor (r d σ : ℝ) (n : ℕ) :
    σ ^ 2 * (copyOrbit r d d n).x ^ 2 = σ ^ 2 * d ^ 2 := by
  rw [copy_orbit_constant_server]

/-- No best-iterate loophole remains: every iterate violates any strictly smaller target. -/
theorem copy_target_unattainable (r d σ ε : ℝ) (hε : ε < σ ^ 2 * d ^ 2) :
    ∀ n : ℕ, ε < σ ^ 2 * (copyOrbit r d d n).x ^ 2 := by
  intro n
  rw [copy_stationarity_floor]
  exact hε

def honestMessage1 (r d start : ℝ) (n : ℕ) : ℝ :=
  message r d (copyOrbit r d start n).x (copyOrbit r d start n).pi1

def honestMessage2 (r d start : ℝ) (n : ℕ) : ℝ :=
  message r (-d) (copyOrbit r d start n).x (copyOrbit r d start n).pi2

def pairMean (a b : ℝ) : ℝ := (a + b) / 2

def pairVariance (a b : ℝ) : ℝ :=
  ((a - pairMean a b) ^ 2 + (b - pairMean a b) ^ 2) / 2

/-- Nonzero heterogeneity remains in the ACTUAL reports after including the old multiplier. -/
theorem honest_message_centers (r d start : ℝ) (n : ℕ) :
    honestMessage1 r d start n -
        pairMean (honestMessage1 r d start n) (honestMessage2 r d start n) =
      -(1 - r * (rate r) ^ n) * d ∧
    honestMessage2 r d start n -
        pairMean (honestMessage1 r d start n) (honestMessage2 r d start n) =
      (1 - r * (rate r) ^ n) * d := by
  simp only [honestMessage1, honestMessage2, copy_orbit_closed_form]
  dsimp [pairMean, message, multiplier, endpoint]
  constructor <;> ring

/-- S9 for two equally weighted honest clients, proved from the full attacked orbit. -/
theorem honest_message_variance (r d start : ℝ) (n : ℕ) :
    pairVariance (honestMessage1 r d start n) (honestMessage2 r d start n) =
      (1 - r * (rate r) ^ n) ^ 2 * d ^ 2 := by
  unfold pairVariance
  obtain ⟨h1, h2⟩ := honest_message_centers r d start n
  rw [h1, h2]
  ring

theorem pair_variance_formula (a b : ℝ) : pairVariance a b = (a - b) ^ 2 / 4 := by
  unfold pairVariance pairMean
  ring

theorem pair_variance_copy_zero (b : ℝ) : pairVariance b b = 0 := by
  rw [pair_variance_formula]
  ring

theorem pair_variance_pos_of_ne (a b : ℝ) (hab : a ≠ b) : 0 < pairVariance a b := by
  rw [pair_variance_formula]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (by norm_num)

/-- The three possible h=2 subsets when report 3 copies report 2. -/
inductive ReportPair
  | firstSecond
  | firstCopy
  | secondCopy

def selectedVariance (a b : ℝ) : ReportPair → ℝ
  | .firstSecond => pairVariance a b
  | .firstCopy => pairVariance a b
  | .secondCopy => pairVariance b b

def selectedMean (a b : ℝ) : ReportPair → ℝ
  | .firstSecond => pairMean a b
  | .firstCopy => pairMean a b
  | .secondCopy => pairMean b b

/-- Any exact minimum-variance pair must output the copied honest report when a ≠ b. -/
theorem exact_minvar_copy_output (a b : ℝ) (hab : a ≠ b) (P : ReportPair)
    (hmin : ∀ Q : ReportPair, selectedVariance a b P ≤ selectedVariance a b Q) :
    selectedMean a b P = b := by
  have hzero := hmin .secondCopy
  have hpos := pair_variance_pos_of_ne a b hab
  cases P with
  | firstSecond =>
    dsimp [selectedVariance] at hzero
    rw [pair_variance_copy_zero] at hzero
    linarith
  | firstCopy =>
    dsimp [selectedVariance] at hzero
    rw [pair_variance_copy_zero] at hzero
    linarith
  | secondCopy =>
    dsimp [selectedMean, pairMean]
    ring

/-- The dual difference recursion is independent of the shared server value x. -/
theorem multiplier_difference (r d x pi1 pi2 : ℝ) :
    multiplier r d x pi1 - multiplier r (-d) x pi2 =
      rate r * (pi1 - pi2) - (1 - r) * d := by
  unfold multiplier endpoint rate
  ring

/-- Arbitrary server sequence: no assumption is made about its attack or convergence. -/
def honestDualOrbit (r d : ℝ) (x : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    (multiplier r d (x n) (honestDualOrbit r d x n).1,
      multiplier r (-d) (x n) (honestDualOrbit r d x n).2)

theorem arbitrary_server_dual_difference (r d : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (honestDualOrbit r d x n).1 - (honestDualOrbit r d x n).2 =
      -2 * d * (1 - (rate r) ^ n) := by
  induction n with
  | zero => simp [honestDualOrbit]
  | succ n ih =>
    simp only [honestDualOrbit]
    rw [multiplier_difference, ih, pow_succ]
    unfold rate
    ring

/-- The heterogeneous report difference holds for every shared server path. -/
theorem arbitrary_server_message_difference (r d : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    message r d (x n) (honestDualOrbit r d x n).1 -
        message r (-d) (x n) (honestDualOrbit r d x n).2 =
      -2 * (1 - r * (rate r) ^ n) * d := by
  calc
    _ = r * ((honestDualOrbit r d x n).1 - (honestDualOrbit r d x n).2) -
        2 * (1 - r) * d := by
      rw [message_expansion, message_expansion]
      ring
    _ = _ := by
      rw [arbitrary_server_dual_difference]
      ring

/-- S9 without a copy-attack restriction: actual messages for any common server trajectory. -/
theorem arbitrary_server_message_variance (r d : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    pairVariance (message r d (x n) (honestDualOrbit r d x n).1)
        (message r (-d) (x n) (honestDualOrbit r d x n).2) =
      (1 - r * (rate r) ^ n) ^ 2 * d ^ 2 := by
  rw [pair_variance_formula, arbitrary_server_message_difference]
  ring

theorem copy_amplitude_pos (r d : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hd : 0 < d) (n : ℕ) : 0 < (1 - r * (rate r) ^ n) * d := by
  have hp : (rate r) ^ n ≤ 1 :=
    pow_le_one₀ (le_of_lt (rate_pos r hr0)) (le_of_lt (rate_lt_one r hr1))
  have hmul : r * (rate r) ^ n ≤ r := by
    simpa using mul_le_mul_of_nonneg_left hp (le_of_lt hr0)
  exact mul_pos (by linarith) hd

theorem honest_messages_distinct (r d start : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hd : 0 < d) (n : ℕ) : honestMessage1 r d start n ≠ honestMessage2 r d start n := by
  intro heq
  obtain ⟨h1, h2⟩ := honest_message_centers r d start n
  have hpos := copy_amplitude_pos r d hr0 hr1 hd n
  rw [heq] at h1 h2
  linarith

/-- The constructed orbit's server step is exactly that of ANY exact MinVar minimizer. -/
theorem copy_orbit_realizes_minvar (r d start : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hd : 0 < d) (n : ℕ) (P : ReportPair)
    (hmin : ∀ Q : ReportPair,
      selectedVariance (honestMessage1 r d start n) (honestMessage2 r d start n) P ≤
        selectedVariance (honestMessage1 r d start n) (honestMessage2 r d start n) Q) :
    (copyOrbit r d start n).x +
        selectedMean (honestMessage1 r d start n) (honestMessage2 r d start n) P =
      (copyOrbit r d start (n + 1)).x := by
  rw [exact_minvar_copy_output _ _
    (honest_messages_distinct r d start hr0 hr1 hd n) P hmin]
  rfl

/-- The recurrence defining localOrbit is the actual scalar gradient step after q substitution. -/
theorem local_step_gradient_form (σ β y x p : ℝ) :
    (1 - 2 * σ / β) * y + (1 - (1 - 2 * σ / β)) / 2 * (x - p) =
      y - σ / β * (2 * y - x + p) := by
  ring

theorem shifted_dual_step (r b x pi : ℝ) :
    multiplier r b x pi + b = dualStep r x (pi + b) := by
  unfold multiplier endpoint dualStep rate
  ring

/-- The clean server mean gives precisely the primal row of M, with no missing dual term. -/
theorem average_server_step (r d x pi1 pi2 : ℝ) :
    x + pairMean (message r d x pi1) (message r (-d) x pi2) =
      primalStep r x (pairMean (pi1 + d) (pi2 - d)) := by
  unfold message multiplier endpoint pairMean primalStep
  ring

/-- The shifted average new dual gives precisely the second row of M. -/
theorem average_shifted_dual_step (r d x pi1 pi2 : ℝ) :
    pairMean (multiplier r d x pi1 + d) (multiplier r (-d) x pi2 - d) =
      dualStep r x (pairMean (pi1 + d) (pi2 - d)) := by
  unfold multiplier endpoint pairMean dualStep rate
  ring

/-- The actual copy error saturates the honest report variance with factor one. -/
theorem copy_error_squared_eq_variance (r d start : ℝ) (n : ℕ) :
    (honestMessage2 r d start n -
        pairMean (honestMessage1 r d start n) (honestMessage2 r d start n)) ^ 2 =
      pairVariance (honestMessage1 r d start n) (honestMessage2 r d start n) := by
  obtain ⟨_, h2⟩ := honest_message_centers r d start n
  rw [h2, honest_message_variance]
  ring

/-- In particular the attack respects the manuscript's MinVar guarantee κ = 4. -/
theorem copy_error_respects_robust_bound (r d start : ℝ) (n : ℕ) :
    (honestMessage2 r d start n -
        pairMean (honestMessage1 r d start n) (honestMessage2 r d start n)) ^ 2 ≤
      4 * pairVariance (honestMessage1 r d start n) (honestMessage2 r d start n) := by
  rw [copy_error_squared_eq_variance, honest_message_variance]
  have hv : 0 ≤ (1 - r * (rate r) ^ n) ^ 2 * d ^ 2 := by positivity
  linarith

end Convergence.CurrentDynamics

#print axioms Convergence.CurrentDynamics.energy_determinant
#print axioms Convergence.CurrentDynamics.energy_square_completion
#print axioms Convergence.CurrentDynamics.energy_nonneg
#print axioms Convergence.CurrentDynamics.energy_pos
#print axioms Convergence.CurrentDynamics.energy_exact_step
#print axioms Convergence.CurrentDynamics.energy_input_step
#print axioms Convergence.CurrentDynamics.rate_square_gap
#print axioms Convergence.CurrentDynamics.full_energy_contraction
#print axioms Convergence.CurrentDynamics.rate_pos
#print axioms Convergence.CurrentDynamics.rate_lt_one
#print axioms Convergence.CurrentDynamics.local_steps_rate_strict
#print axioms Convergence.CurrentDynamics.local_steps_margin_strict
#print axioms Convergence.CurrentDynamics.finite_energy_window
#print axioms Convergence.CurrentDynamics.local_orbit_closed_form
#print axioms Convergence.CurrentDynamics.endpoint_from_local_sweep
#print axioms Convergence.CurrentDynamics.message_expansion
#print axioms Convergence.CurrentDynamics.CopyState.ext
#print axioms Convergence.CurrentDynamics.copy_step_shift
#print axioms Convergence.CurrentDynamics.copy_orbit_closed_form
#print axioms Convergence.CurrentDynamics.free_orbit_zero
#print axioms Convergence.CurrentDynamics.copy_orbit_constant_server
#print axioms Convergence.CurrentDynamics.copy_initial_duals
#print axioms Convergence.CurrentDynamics.copy_stationarity_floor
#print axioms Convergence.CurrentDynamics.copy_target_unattainable
#print axioms Convergence.CurrentDynamics.honest_message_centers
#print axioms Convergence.CurrentDynamics.honest_message_variance
#print axioms Convergence.CurrentDynamics.pair_variance_formula
#print axioms Convergence.CurrentDynamics.pair_variance_copy_zero
#print axioms Convergence.CurrentDynamics.pair_variance_pos_of_ne
#print axioms Convergence.CurrentDynamics.exact_minvar_copy_output
#print axioms Convergence.CurrentDynamics.multiplier_difference
#print axioms Convergence.CurrentDynamics.arbitrary_server_dual_difference
#print axioms Convergence.CurrentDynamics.arbitrary_server_message_difference
#print axioms Convergence.CurrentDynamics.arbitrary_server_message_variance
#print axioms Convergence.CurrentDynamics.copy_amplitude_pos
#print axioms Convergence.CurrentDynamics.honest_messages_distinct
#print axioms Convergence.CurrentDynamics.copy_orbit_realizes_minvar
#print axioms Convergence.CurrentDynamics.local_step_gradient_form
#print axioms Convergence.CurrentDynamics.shifted_dual_step
#print axioms Convergence.CurrentDynamics.average_server_step
#print axioms Convergence.CurrentDynamics.average_shifted_dual_step
#print axioms Convergence.CurrentDynamics.copy_error_squared_eq_variance
#print axioms Convergence.CurrentDynamics.copy_error_respects_robust_bound
