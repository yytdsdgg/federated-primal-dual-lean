import Convergence.CurrentL1
import Convergence.EndpointGeometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! Finite honest objectives, model definitions and explicit predicates for the paper audit.
The communication data encode client identities and fixed data, not an implementation of a network.
Regularity is expressed by a local normal graph over an open set of a linear subspace. -/

noncomputable section

open scoped BigOperators InnerProductSpace
open Set

namespace Convergence.PaperObjects

abbrev V := CurrentL1.Vec

/-- Fixed public positive weights, an honest majority and nonempty honest datasets. -/
structure Population (m : ℕ) (Sample : Type*) where
  honest : Finset (Fin m)
  weight : Fin m → ℝ
  data : Fin m → Finset Sample
  honest_nonempty : honest.Nonempty
  majority : m < 2 * honest.card
  weight_pos : ∀ i, 0 < weight i
  data_nonempty : ∀ i ∈ honest, (data i).Nonempty

def normalizedWeight {m : ℕ} {Sample : Type*} (p : Population m Sample)
    (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  p.weight i / (∑ j ∈ S, p.weight j)

theorem normalizedWeight_sum {m : ℕ} {Sample : Type*} (p : Population m Sample)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    ∑ i ∈ S, normalizedWeight p S i = 1 := by
  have h : 0 < ∑ i ∈ S, p.weight i :=
    Finset.sum_pos (fun i _ => p.weight_pos i) hS
  unfold normalizedWeight
  rw [← Finset.sum_div, div_self h.ne']

def localLoss {m n : ℕ} {Sample : Type*} (p : Population m Sample)
    (f : V n → Sample → ℝ) (i : Fin m) (x : V n) : ℝ :=
  (∑ z ∈ p.data i, f x z) / (p.data i).card

def objective {m n : ℕ} {Sample : Type*} (p : Population m Sample) (S : Finset (Fin m))
    (f : V n → Sample → ℝ) (μ : ℝ) (x : V n) : ℝ :=
  (∑ i ∈ S, normalizedWeight p S i * localLoss p f i x) + μ * CurrentL1.l1 x

/-- Nonempty compact, boundaryless embedded manifold in local C² graph form. -/
def EmbeddedGeometry {n : ℕ} (M : Set (V n)) : Prop :=
  M.Nonempty ∧ IsCompact M ∧ ∃ dimension : ℕ, ∀ x ∈ M,
    ∃ (T : Submodule ℝ (V n)) (U : Set T) (O : Set (V n)) (g : T → V n),
      Module.finrank ℝ T = dimension ∧ IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ 2 g U ∧ g 0 = 0 ∧ (∀ u ∈ U, ∀ v : T, ⟪g u, (v : V n)⟫_ℝ = 0) ∧
      M ∩ O = ((fun u : T => x + (u : V n) + g u) '' U) ∩ O

/-- The bounded convex open neighbourhood, C¹ sample losses and local gradient constants. -/
def SampleSmoothness {m n : ℕ} {Sample : Type*} (p : Population m Sample)
    (M : Set (V n)) (r₀ : ℝ) (f : V n → Sample → ℝ) : Prop :=
  ∃ (O : Set (V n)) (c : Sample → ℝ), IsOpen O ∧ Bornology.IsBounded O ∧
    Convex ℝ O ∧ Metric.cthickening (2*r₀) M ⊆ O ∧
    ∀ i ∈ p.honest, ∀ z ∈ p.data i, 0 ≤ c z ∧ ContDiffOn ℝ 1 (fun x => f x z) O ∧
      ∀ x ∈ O, ∀ y ∈ O, ‖gradient (fun w => f w z) x - gradient (fun w => f w z) y‖
        ≤ c z * ‖x - y‖

def IsNearest {n : ℕ} (M : Set (V n)) (c x : V n) : Prop :=
  x ∈ M ∧ ∀ y ∈ M, ‖x - c‖ ≤ ‖y - c‖

def safeguard {n : ℕ} (R : ℝ) (u : V n) : V n :=
  if u = 0 then 0 else min 1 (R / ‖u‖) • u

def IsStationary {n : ℕ} (M : Set (V n)) (x g : V n) (P : V n → V n) (μ : ℝ) : Prop :=
  x ∈ M ∧ ∃ z, CurrentComposite.IsSubgradient CurrentL1.l1 x z ∧ P (g + μ • z) = 0

def correctedReport {n : ℕ} (client server multiplier : V n) (σ : ℝ) : V n :=
  client - server + σ⁻¹ • multiplier

def dualUpdate {n : ℕ} (client server multiplier : V n) (σ : ℝ) : V n :=
  multiplier + σ • (client - server)

def serverDamping {n : ℕ} (lam σ τ R : ℝ) (d : V n) : ℝ :=
  let D := ‖d‖ + 3 * lam * Real.sqrt n / σ
  if D = 0 then τ else min τ (R / D)

def serverModel {n : ℕ} (c : V n) (lam t : ℝ) (w : V n) : ℝ :=
  lam * CurrentL1.l1 w + ‖w - c‖ ^ 2 / (2 * t)

def tangentModel {n : ℕ} (y a : V n) (B : V n → V n) (μ lam : ℝ) (u : V n) : ℝ :=
  ⟪a, u⟫_ℝ + ⟪u, B u⟫_ℝ / 2 + (μ - lam) * CurrentL1.l1 (y + u)

/-- Finite means over lists of sample indices allow repetitions. -/
def batchMean {E : Type*} [AddCommMonoid E] [Module ℝ E] (b : List E) : E :=
  ((b.length : ℝ)⁻¹) • b.sum

/-- One measurable rule, fixed before the choice of an admissible honest set. -/
def RobustAggregation {m n : ℕ} (family : Finset (Finset (Fin m))) (a : Fin m → ℝ)
    (κ : ℝ) (agg : (Fin m → V n) → V n) : Prop :=
  @Measurable _ _ (borel (Fin m → V n)) (borel (V n)) agg ∧
  EndpointGeometry.RobustOn family a κ agg

def localObjective {n : ℕ} (H : V n → ℝ) (μ lam σ : ℝ) (s π w : V n) : ℝ :=
  H w + (μ-lam)*CurrentL1.l1 w + ⟪π, w-s⟫_ℝ + (σ/2)*‖w-s‖^2

def ambientSurrogate {n : ℕ} (μ lam σ ρ : ℝ) (Q : V n → V n) (y s π g w : V n) : ℝ :=
  ⟪g, w-y⟫_ℝ + (μ-lam)*CurrentL1.l1 w + ⟪π, w-s⟫_ℝ + (σ/2)*‖w-s‖^2
    + (ρ/2)*⟪w-y, Q (w-y)⟫_ℝ

def metricAndLinearTerm {n : ℕ} (σ ρ : ℝ) (Q : V n → V n) (y s π g : V n) :
    (V n → V n) × V n := (fun u => σ • u + ρ • Q u, g + π + σ • (y-s))

def tube {n : ℕ} (M : Set (V n)) (r : ℝ) : Set (V n) := Metric.cthickening r M

/-- Stationarity, common tangent Hessian and the admissible finite local-step window.
    The chart regularity and exact algorithmic oracles are separate hypotheses in the paper. -/
def LocalTangentData {m n : ℕ} (H : Finset (Fin m)) (T : Submodule ℝ (V n))
    (w gradΦ : V n) (hess : Fin m → T → T) (σ β rmin : ℝ) (E Emax : ℕ) : Prop :=
  (∀ j, w j ≠ 0) ∧ gradΦ = 0 ∧ (∀ i ∈ H, ∀ u : T, hess i u = σ • u) ∧
  0 < σ ∧ 2 * σ < β ∧ 2 ≤ Emax ∧ 1 / 9 < rmin ∧
  rmin ≤ (1 - 2 * σ / β) ^ Emax ∧ 1 ≤ E ∧ E ≤ Emax

/-- Identities required of the finite-sample model on the affine patch.
    The sampling law, initialization and invariance statements are not built into the identity. -/
def AffinePatchLoss {m d n : ℕ} {Sample : Type*} (p : Population m Sample)
    (M : Set (V n)) (w signVec : V n) (U : V d →ₗᵢ[ℝ] V n)
    (f : Fin m → Sample → V n → ℝ) (b : Fin m → V d) (noise : Fin m → Sample → V d)
    (C : Fin m → Sample → ℝ) (R σ μ : ℝ) : Prop :=
  0 < R ∧ (∀ x : V d, ‖x‖ < R → w + U x ∈ M ∧
    (∀ j, (w + U x) j ≠ 0 ∧ signVec j = (if 0 < (w + U x) j then 1 else -1)) ∧
    ∀ i ∈ p.honest, ∀ z ∈ p.data i, f i z (w + U x) =
      σ / 2 * ‖x‖ ^ 2 + ⟪b i + noise i z, x⟫_ℝ - μ * ⟪signVec, w + U x⟫_ℝ + C i z) ∧
  (∑ i ∈ p.honest, normalizedWeight p p.honest i • b i) = 0 ∧
  ∀ i ∈ p.honest, (∑ z ∈ p.data i, noise i z) = 0

theorem safeguard_norm {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (u : V n) :
    ‖safeguard R u‖ ≤ R := by
  by_cases h : u = 0
  · simpa [h, safeguard] using hR
  have hu := norm_pos_iff.mpr h
  have hm : 0 ≤ min 1 (R / ‖u‖) := le_min zero_le_one (div_nonneg hR hu.le)
  rw [safeguard, if_neg h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
  exact (le_div_iff₀ hu).mp (min_le_right _ _)

theorem safeguard_tangent {n : ℕ} (T : Submodule ℝ (V n)) (R : ℝ) {u : V n} (hu : u ∈ T) :
    safeguard R u ∈ T := by
  unfold safeguard
  split
  · exact T.zero_mem
  · exact T.smul_mem _ hu

theorem nearest_displacement {n : ℕ} {M : Set (V n)} {s u x : V n} (hs : s ∈ M)
    (hx : IsNearest M (s + u) x) : ‖x - s‖ ≤ 2 * ‖u‖ := by
  have h := hx.2 s hs
  rw [show s - (s + u) = -u by abel, norm_neg] at h
  have h' := norm_add_le (x - (s + u)) u
  rw [show x - (s + u) + u = x - s by abel] at h'
  linarith

/-- The ambient surrogate is exactly its quadratic displacement model before imposing tangency. -/
theorem ambient_model_increment {n : ℕ} (μ lam σ ρ : ℝ) (Q : V n →L[ℝ] V n)
    (y s π g u : V n) :
    let B : V n → V n := fun v => σ • v + ρ • Q v
    let a := g + π + σ • (y - s)
    ambientSurrogate μ lam σ ρ Q y s π g (y + u) - ambientSurrogate μ lam σ ρ Q y s π g y =
      tangentModel y a B μ lam u - tangentModel y a B μ lam 0 := by
  have shift : y + u - s = (y - s) + u := by abel
  simp only [ambientSurrogate, tangentModel, shift, add_sub_cancel_left, sub_self, map_zero,
    add_zero, smul_zero, inner_zero_right, inner_zero_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, norm_add_sq_real, real_inner_self_eq_norm_sq]
  ring

/-- For a retracted chord of displacement u+e, this is the exact model value error. -/
theorem retraction_model_discrepancy {n : ℕ} (y a u e : V n) (B : V n →L[ℝ] V n)
    (μ lam : ℝ) (hsym : ∀ v w, ⟪v, B w⟫_ℝ = ⟪B v, w⟫_ℝ) :
    tangentModel y a B μ lam (u + e) - tangentModel y a B μ lam u =
      ⟪a + B u, e⟫_ℝ + ⟪e, B e⟫_ℝ / 2 +
        (μ-lam) * (CurrentL1.l1 (y+u+e) - CurrentL1.l1 (y+u)) := by
  simp only [tangentModel, map_add, inner_add_left, inner_add_right, add_assoc]
  rw [hsym u e, real_inner_comm e (B u)]
  ring

/-- A quadratic retraction remainder gives a quadratic model value error, including at zeros. -/
theorem retraction_model_error_bound {n : ℕ} (y a u e : V n) (B : V n →L[ℝ] V n)
    (μ lam C rad : ℝ) (hsym : ∀ v w, ⟪v, B w⟫_ℝ = ⟪B v, w⟫_ℝ)
    (hC : 0 ≤ C) (hr : ‖u‖ ≤ rad) (he : ‖e‖ ≤ C * ‖u‖ ^ 2) :
    |tangentModel y a B μ lam (u+e) - tangentModel y a B μ lam u| ≤
      (‖a‖ + ‖B‖*rad + ‖B‖*(C*rad^2)/2 + |μ-lam| * Real.sqrt n) * (C*‖u‖^2) := by
  have hrad := (norm_nonneg u).trans hr
  have he' : ‖e‖ ≤ C*rad^2 := he.trans (by gcongr)
  have hlin : |⟪a+B u,e⟫_ℝ| ≤ (‖a‖+‖B‖*rad)*‖e‖ := by
    calc
      _ ≤ ‖a+B u‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖a‖+‖B u‖)*‖e‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact (B.le_opNorm _).trans (by gcongr)
  have hquad : |⟪e,B e⟫_ℝ| ≤ ‖e‖*(‖B‖*(C*rad^2)) := by
    apply (abs_real_inner_le_norm _ _).trans
    gcongr
    exact (B.le_opNorm _).trans (by gcongr)
  have hreg : |CurrentL1.l1 (y+u+e) - CurrentL1.l1 (y+u)| ≤ Real.sqrt n * ‖e‖ := by
    simpa only [add_sub_cancel_left] using CurrentL1.l1_lipschitz (y+u+e) (y+u)
  rw [retraction_model_discrepancy y a u e B μ lam hsym]
  calc
    _ ≤ (|⟪a+B u,e⟫_ℝ| + |⟪e,B e⟫_ℝ / 2|) +
        |(μ-lam)*(CurrentL1.l1 (y+u+e) - CurrentL1.l1 (y+u))| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ((‖a‖+‖B‖*rad)*‖e‖ + ‖e‖*(‖B‖*(C*rad^2))/2) +
        |μ-lam| * (Real.sqrt n*‖e‖) := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), abs_mul]
      gcongr
    _ = (‖a‖ + ‖B‖*rad + ‖B‖*(C*rad^2)/2 + |μ-lam| * Real.sqrt n)*‖e‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

#print axioms ambient_model_increment
#print axioms retraction_model_discrepancy
#print axioms retraction_model_error_bound

theorem full_projection_bounds {n : ℕ} {M : Set (V n)} {y d z : V n} (hy : y ∈ M)
    (hz : IsNearest M (y + d) z) : ‖z - (y + d)‖ ≤ ‖d‖ ∧ ‖z - y‖ ≤ 2 * ‖d‖ := by
  refine ⟨?_, nearest_displacement hy hz⟩
  simpa only [show y - (y + d) = -d by abel, norm_neg] using hz.2 y hy

end Convergence.PaperObjects

