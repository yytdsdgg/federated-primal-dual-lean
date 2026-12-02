import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Honest primal sublevels for a common penalty. In the sums, index zero denotes the
first communication round after initialization. -/

open scoped BigOperators

namespace Convergence.HonestPrimalLevel

/-- A continuous real-valued energy cuts out a compact sublevel on a compact domain. -/
theorem compact_sublevel {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {energy : X → ℝ} (hc : Continuous energy) (c : ℝ) :
    IsCompact (S ∩ {x | energy x ≤ c}) :=
  hS.inter_right (isClosed_le hc continuous_const)

/-- On the product of one server and h honest copies of a compact manifold, every continuous
energy has compact sublevels; the consensus tuple at the initial point witnesses nonemptiness. -/
theorem honest_product_sublevel {X : Type*} [TopologicalSpace X] {M : Set X} (hM : IsCompact M)
    (h : ℕ) (energy : (M × (Fin h → M)) → ℝ) (hc : Continuous energy)
    (anchor : M) (c : ℝ) (hinit : energy (anchor, fun _ => anchor) ≤ c) :
    IsCompact {x | energy x ≤ c} ∧ Set.Nonempty {x | energy x ≤ c} := by
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
  refine ⟨?_, ⟨(anchor, fun _ => anchor), hinit⟩⟩
  simpa using compact_sublevel (S := Set.univ) isCompact_univ hc c

/-- The potential controls the primal energy with its penalty frozen at the initial value.
`chords` is the weighted sum of squared residuals and `dualPenalty` includes the current penalty. -/
theorem primal_le_potential
    {base dualPenalty chords steps σ₀ σ K E M : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ : σ₀ ≤ σ) (hsteps : 0 ≤ steps) (hchords : 0 ≤ chords)
    (htravel : chords ≤ (33 / 32 : ℝ) ^ 2 * E * steps)
    (hK : 1 + (33 / 32 : ℝ) ^ 2 * E / 2 ≤ K)
    (hdual : -(2 * M ^ 2 / σ) - σ * steps ≤ dualPenalty) :
    base + σ₀ / 2 * chords ≤ base + dualPenalty + K * σ * steps + 2 * M ^ 2 / σ := by
  have h₁ := mul_le_mul_of_nonneg_right hσ hchords
  have h₂ := mul_le_mul_of_nonneg_left htravel (hσ₀.trans hσ)
  have h₃ := mul_le_mul_of_nonneg_right hK (mul_nonneg (hσ₀.trans hσ) hsteps)
  nlinarith only [h₁, h₂, h₃, hdual]

/-- Sum the one-round descent inequality, retaining all nonnegative decreases. -/
theorem potential_le_initial_add_fees
    (potential drop fee : ℕ → ℝ)
    (hstep : ∀ j, potential (j + 1) + drop j ≤ potential j + fee j) (n : ℕ) :
    potential n + ∑ j ∈ Finset.range n, drop j ≤
      potential 0 + ∑ j ∈ Finset.range n, fee j := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith only [ih, hstep n]

/-- A single level contains every stored state up to a fixed finite horizon. -/
theorem finite_horizon_sublevel
    (primal potential drop fee σ : ℕ → ℝ) {σ₀ M : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ j, σ₀ ≤ σ j) (hprimal : ∀ j, primal j ≤ potential j + 2 * M ^ 2 / σ j)
    (hstep : ∀ j, potential (j + 1) + drop j ≤ potential j + fee j)
    (hdrop : ∀ j, 0 ≤ drop j) (hfee : ∀ j, 0 ≤ fee j) {k n : ℕ} (hkn : k ≤ n) :
    primal k ≤ potential 0 + 2 * M ^ 2 / σ₀ + ∑ j ∈ Finset.range n, fee j := by
  have hsum := potential_le_initial_add_fees potential drop fee hstep k
  have hnonneg := Finset.sum_nonneg (s := Finset.range k) (fun j _ => hdrop j)
  have hprefix : ∑ j ∈ Finset.range k, fee j ≤ ∑ j ∈ Finset.range n, fee j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn) (fun j _ _ => hfee j)
  have hscale := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * M ^ 2) hσ₀ (hσ k)
  linarith only [hsum, hnonneg, hprefix, hscale, hprimal k]

/-- With vanishing statistical fees the same level works at every round. -/
theorem zero_fee_sublevel
    (primal potential drop σ : ℕ → ℝ) {σ₀ M : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ j, σ₀ ≤ σ j) (hprimal : ∀ j, primal j ≤ potential j + 2 * M ^ 2 / σ j)
    (hstep : ∀ j, potential (j + 1) + drop j ≤ potential j)
    (hdrop : ∀ j, 0 ≤ drop j) (k : ℕ) :
    primal k ≤ potential 0 + 2 * M ^ 2 / σ₀ := by
  simpa using finite_horizon_sublevel primal potential drop (fun _ => 0) σ hσ₀ hσ hprimal
    (fun j => by simpa using hstep j) hdrop (fun _ => le_rfl) (le_refl k)

end Convergence.HonestPrimalLevel
