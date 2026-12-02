import Convergence.CurrentDynamics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
Coordinate-wise algebra of the actual noisy multiple-local-step iteration.
For a fixed self-adjoint tangent metric, the manuscript applies these identities in an
orthonormal eigenbasis. The spectral theorem and the manifold patch reduction are not
assumed to be formalized here. No aggregation unbiasedness is used.
-/

noncomputable section

namespace Convergence.RobustLocalDynamics

open Convergence.CurrentDynamics
open scoped BigOperators

def noiseFilter (q beta : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q * noiseFilter q beta e n - e n / beta

def localOrbit (q beta x p : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => q * localOrbit q beta x p e n + (1 - q) / 2 * (x - p) - e n / beta

theorem gradient_form (sigma beta y x p e : ℝ) :
    y - (sigma * (2 * y - x + p) + e) / beta =
      (1 - 2 * sigma / beta) * y +
        (1 - (1 - 2 * sigma / beta)) / 2 * (x - p) - e / beta := by
  ring

theorem local_orbit_formula (q beta x p : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    localOrbit q beta x p e n =
      q ^ n * x + (1 - q ^ n) / 2 * (x - p) + noiseFilter q beta e n := by
  induction n with
  | zero => simp [localOrbit, noiseFilter]
  | succ n ih =>
    simp only [localOrbit, noiseFilter, ih, pow_succ]
    ring

theorem endpoint_displacement (q beta x p : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    localOrbit q beta x p e n - x =
      -(1 - q ^ n) / 2 * (x + p) + noiseFilter q beta e n := by
  rw [local_orbit_formula]
  ring

theorem noisy_dual_update (q beta x p : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    p + (localOrbit q beta x p e n - x) =
      dualStep (q ^ n) x p + noiseFilter q beta e n := by
  rw [endpoint_displacement]
  unfold dualStep rate
  ring

theorem noisy_corrected_message (q beta sigma x p b : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    2 * (localOrbit q beta x p e n - x) + p - b / sigma =
      -(1 - q ^ n) * x + q ^ n * p - b / sigma +
        2 * noiseFilter q beta e n := by
  rw [endpoint_displacement]
  ring

theorem noisy_server_update (r x p d eA : ℝ) :
    x + (-(1 - r) * x + r * p + 2 * d) + eA =
      primalStep r x p + 2 * d + eA := by
  unfold primalStep
  ring

theorem centered_message (r x p pbar b sigma d dbar : ℝ) :
    (-(1 - r) * x + r * p - b / sigma + 2 * d) -
      (-(1 - r) * x + r * pbar + 2 * dbar) =
      r * (p - pbar) - b / sigma + 2 * (d - dbar) := by
  ring

/-- Exact energy of the coupled local-noise input (2d,d). -/
theorem local_noise_energy (r d : ℝ) (hr : r ≠ 1) :
    energy r (2 * d) d = 2 / (1 - r) * d ^ 2 := by
  unfold energy
  have hd : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

/-- A pure server input has no spectral condition-number factor. -/
theorem server_noise_energy (r eA : ℝ) : energy r eA 0 = eA ^ 2 := by
  simp [energy]

theorem joint_noise_energy (r d eA : ℝ) (hr : r ≠ 1) :
    energy r (2 * d + eA) d = 2 / (1 - r) * d ^ 2 + 3 * d * eA + eA ^ 2 := by
  unfold energy
  have hd : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  ring

/-- Summing coordinate certificates yields the non-scalar spectral energy bound. -/
theorem spectral_energy_contraction {I : Type*} (ids : Finset I)
    (r x p D : I → ℝ) (cmax : ℝ)
    (hrlow : ∀ i ∈ ids, 1 / 9 < r i) (hrhigh : ∀ i ∈ ids, r i < 1)
    (hD : ∀ i ∈ ids, 0 ≤ D i)
    (hrate : ∀ i ∈ ids, (rate (r i)) ^ 2 ≤ cmax ^ 2) :
    (∑ i ∈ ids, (energy (r i) (primalStep (r i) (x i) (p i))
      (dualStep (r i) (x i) (p i)) + (rate (r i)) ^ 2 * D i)) ≤
      cmax ^ 2 * ∑ i ∈ ids, (energy (r i) (x i) (p i) + D i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hn : 0 ≤ energy (r i) (x i) (p i) + D i :=
    add_nonneg (energy_nonneg _ _ _ (hrlow i hi) (hrhigh i hi)) (hD i hi)
  exact (full_energy_contraction _ _ _ _ (hrlow i hi) (hrhigh i hi)).trans
    (mul_le_mul_of_nonneg_right (hrate i hi) hn)

/-- A concrete interval for E=3, eigenvalues B/sigma in [4,4.1], and kappa=4. -/
theorem nonempty_byzantine_window :
    (1 / 9 : ℝ) < (1 / 2 : ℝ) ^ 3 ∧
      (1 + (21 / 41 : ℝ) ^ 3) / 2 + 2 * (21 / 41 : ℝ) ^ 3 < 1 := by
  norm_num

#print axioms gradient_form
#print axioms local_orbit_formula
#print axioms endpoint_displacement
#print axioms noisy_dual_update
#print axioms noisy_corrected_message
#print axioms noisy_server_update
#print axioms centered_message
#print axioms local_noise_energy
#print axioms server_noise_energy
#print axioms joint_noise_energy
#print axioms spectral_energy_contraction
#print axioms nonempty_byzantine_window

end Convergence.RobustLocalDynamics
