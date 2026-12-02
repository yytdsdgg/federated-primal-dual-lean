import Convergence.Algebra
import Mathlib.Order.Filter.Extr

/-! Regularizer allocation on the consensus set and the exact safeguarded server problem. -/

noncomputable section

namespace Convergence.ServerSquareAudit

open scoped BigOperators InnerProductSpace

variable {V I : Type*}

/-- Data and penalty allocated to an individual client's copy. -/
def clientCost (H r : V → ℝ) (μ lam : ℝ) (w : V) : ℝ := H w + (μ - lam) * r w

/-- Objective on independent copies, with the remainder of the regularizer at the server. -/
def splitObjective (clients : Finset I) (a : I → ℝ) (H : I → V → ℝ) (r : V → ℝ)
    (μ lam : ℝ) (w : V) (copies : I → V) : ℝ :=
  (∑ i ∈ clients, a i * clientCost (H i) r μ lam (copies i)) + lam * r w

/-- For normalized honest weights the consensus objective agrees for every allocation,
and in particular throughout the admissible interval from zero to the penalty weight. -/
theorem split_on_consensus (clients : Finset I) (a : I → ℝ) (H : I → V → ℝ) (r : V → ℝ)
    (μ lam : ℝ) (w : V) (copies : I → V) (hmass : ∑ i ∈ clients, a i = 1)
    (heq : ∀ i ∈ clients, copies i = w) :
    splitObjective clients a H r μ lam w copies = (∑ i ∈ clients, a i * H i w) + μ * r w := by
  have hlocal : (∑ i ∈ clients, a i * clientCost (H i) r μ lam (copies i)) =
      ∑ i ∈ clients, (a i * H i w + a i * ((μ - lam) * r w)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [heq i hi, clientCost, mul_add]
  rw [splitObjective, hlocal, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]
  ring

/-- Minimizing over feasible consensus copies is equivalent to minimizing the unsplit
objective on the original feasible set. Coordinates outside the honest set are immaterial. -/
theorem consensus_optimal_iff (M : Set V) (clients : Finset I) (a : I → ℝ)
    (H : I → V → ℝ) (r : V → ℝ) (μ lam : ℝ) (w : V) (copies : I → V)
    (hmass : ∑ i ∈ clients, a i = 1) (heq : ∀ i ∈ clients, copies i = w) :
    (w ∈ M ∧ ∀ z ∈ M, ∀ X : I → V, (∀ i ∈ clients, X i = z) →
      splitObjective clients a H r μ lam w copies ≤ splitObjective clients a H r μ lam z X) ↔
    (w ∈ M ∧ IsMinOn (fun z => (∑ i ∈ clients, a i * H i z) + μ * r z) M w) := by
  rw [isMinOn_iff]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun z hz => ?_⟩
    simpa only [split_on_consensus clients a H r μ lam w copies hmass heq,
      split_on_consensus clients a H r μ lam z (fun _ => z) hmass (fun _ _ => rfl)] using
      h z hz (fun _ => z) (fun _ _ => rfl)
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun z hz X hX => ?_⟩
    simpa only [split_on_consensus clients a H r μ lam w copies hmass heq,
      split_on_consensus clients a H r μ lam z X hmass hX] using h z hz

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Damped robust model before completing the square, at the server broadcast s. -/
def damped (r : V → ℝ) (lam σ θ : ℝ) (s d w : V) : ℝ :=
  lam * r w + σ / 2 * ‖w - (s + d)‖ ^ 2 + σ * (1 - θ) / (2 * θ) * ‖w - s‖ ^ 2

/-- Model centered at the damped robust displacement. -/
def centered (r : V → ℝ) (lam σ θ : ℝ) (s d w : V) : ℝ :=
  lam * r w + σ / (2 * θ) * ‖w - (s + θ • d)‖ ^ 2

/-- The completed square differs from the undivided model by a constant independent of w.
Positivity of θ suffices for the identity, in particular when θ ≤ 1 and σ > 0. -/
theorem server_proximal_square (r : V → ℝ) (lam σ θ : ℝ) (hθ : 0 < θ) (s d w : V) :
    damped r lam σ θ s d w = centered r lam σ θ s d w + σ * (1 - θ) / 2 * ‖d‖ ^ 2 := by
  have hsub (v : V) : w - (s + v) = (w - s) - v := by abel
  simp only [damped, centered, hsub, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
  field_simp [hθ.ne']
  ring

/-- Both server subproblems have precisely the same feasible global minimizers for
any feasible set and any common regularizer. No convexity of the set is required. -/
theorem same_server_minimizers (M : Set V) (r : V → ℝ) (lam σ θ : ℝ) (hθ : 0 < θ) (s d : V) :
    {w | w ∈ M ∧ IsMinOn (damped r lam σ θ s d) M w} =
      {w | w ∈ M ∧ IsMinOn (centered r lam σ θ s d) M w} := by
  ext w
  simp only [Set.mem_setOf_eq, isMinOn_iff, server_proximal_square r lam σ θ hθ s d,
    add_le_add_iff_right]

end Convergence.ServerSquareAudit

#print axioms Convergence.ServerSquareAudit.split_on_consensus
#print axioms Convergence.ServerSquareAudit.consensus_optimal_iff
#print axioms Convergence.ServerSquareAudit.server_proximal_square
#print axioms Convergence.ServerSquareAudit.same_server_minimizers
