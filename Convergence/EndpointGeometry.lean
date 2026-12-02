import Convergence.ServerGrowth
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Endpoint selection uses the actual minimum and maximum over admissible reports.
Separate aggregation uses orthogonal projections in a real inner-product space.
The server estimate uses the preceding theorem's growth at the old broadcast and
the geometric normal-chord bound; neither a descent inequality nor an error estimate
for the combined direction is an assumption. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace Convergence.EndpointGeometry

variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def candidateMean (a r : I → ℝ) (H : Finset I) : ℝ :=
  (∑ i ∈ H, a i * r i) / (∑ i ∈ H, a i)

inductive Endpoint where
  | client
  | server
  deriving DecidableEq

def coeff (μ : ℝ) : Endpoint → ℝ
  | .client => 0
  | .server => μ

/-- Missing or tied timing estimates keep the old endpoint. -/
def select (L U v : ℝ) (tClient tServer : Option ℝ) (old : Endpoint) : Endpoint :=
  match tClient, tServer, old with
  | some c, some s, .client => if s < c ∧ v ≤ L then .server else .client
  | some c, some s, .server => if c < s ∧ U ≤ v then .client else .server
  | _, _, _ => old

def splitEnergy (base μ q v : ℝ) (e : Endpoint) : ℝ :=
  base + (μ - coeff μ e) * q + coeff μ e * v

theorem switch_energy_nonincrease {μ : ℝ} (hμ : 0 ≤ μ)
    (family : Finset (Finset I)) (a r : I → ℝ) (H : Finset I) (hH : H ∈ family)
    (v base : ℝ) (tClient tServer : Option ℝ) (old : Endpoint) :
    let candidates := family.image (candidateMean a r)
    let q := candidateMean a r H
    let hmem := Finset.mem_image_of_mem (candidateMean a r) hH
    let new := select (candidates.min' ⟨q, hmem⟩) (candidates.max' ⟨q, hmem⟩)
      v tClient tServer old
    splitEnergy base μ q v new - splitEnergy base μ q v old =
      (coeff μ new - coeff μ old) * (v - q) ∧
    splitEnergy base μ q v new ≤ splitEnergy base μ q v old := by
  dsimp only
  set q := candidateMean a r H
  set C := family.image (candidateMean a r)
  have hq : q ∈ C := Finset.mem_image_of_mem _ hH
  have hl := C.min'_le q hq
  have hu := C.le_max' q hq
  constructor
  · unfold splitEnergy
    ring
  · cases tClient <;> cases tServer <;> cases old <;> simp only [select] <;>
      try exact le_rfl
    all_goals split_ifs with hg
    all_goals try exact le_rfl
    · simp only [splitEnergy, coeff]; nlinarith [mul_nonneg hμ (sub_nonneg.mpr (hg.2.trans hl))]
    · simp only [splitEnergy, coeff]; nlinarith [mul_nonneg hμ (sub_nonneg.mpr (hu.trans hg.2))]

/-- Evaluate the same augmented Lagrangian at a different allocation. The arbitrary
local costs collect loss, multiplier and quadratic-penalty terms at this fixed state. -/
def lagrangianAt (H : Finset I) (a r cost : I → ℝ) (μ v : ℝ) (e : Endpoint) : ℝ :=
  coeff μ e * v +
    ∑ i ∈ H, (a i / (∑ j ∈ H, a j)) * (cost i + (μ - coeff μ e) * r i)

theorem lagrangian_decomposition (H : Finset I) (a r cost : I → ℝ) (μ v : ℝ)
    (e : Endpoint) :
    lagrangianAt H a r cost μ v e =
      splitEnergy (candidateMean a cost H) μ (candidateMean a r H) v e := by
  simp only [lagrangianAt, splitEnergy, candidateMean, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  let w := (∑ j ∈ H, a j)⁻¹
  change coeff μ e * v + ((∑ i ∈ H, a i * w * cost i) +
    ∑ i ∈ H, a i * w * ((μ - coeff μ e) * r i)) = _
  have hc : (∑ i ∈ H, a i * w * cost i) = ∑ i ∈ H, a i * cost i * w := by
    apply Finset.sum_congr rfl; intro i _; ring
  have hr : (∑ i ∈ H, a i * w * ((μ - coeff μ e) * r i)) =
      ∑ i ∈ H, (μ - coeff μ e) * (a i * r i * w) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hc, hr]
  ring

/-- The full switching identity, with honest reports checked only on H. -/
theorem switch_lagrangian {μ : ℝ} (hμ : 0 ≤ μ) (family : Finset (Finset I))
    (a truth report cost : I → ℝ) (H : Finset I) (hH : H ∈ family)
    (honest : ∀ i ∈ H, report i = truth i) (v : ℝ)
    (tClient tServer : Option ℝ) (old : Endpoint) :
    let candidates := family.image (candidateMean a report)
    let q := candidateMean a report H
    let hmem := Finset.mem_image_of_mem (candidateMean a report) hH
    let new := select (candidates.min' ⟨q, hmem⟩) (candidates.max' ⟨q, hmem⟩)
      v tClient tServer old
    lagrangianAt H a truth cost μ v new - lagrangianAt H a truth cost μ v old =
      (coeff μ new - coeff μ old) * (v - candidateMean a truth H) ∧
    lagrangianAt H a truth cost μ v new ≤ lagrangianAt H a truth cost μ v old := by
  have hq : candidateMean a truth H = candidateMean a report H := by
    unfold candidateMean
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [honest i hi]
  dsimp only
  simp only [lagrangian_decomposition, hq]
  exact switch_energy_nonincrease hμ family a report H hH v (candidateMean a cost H)
    tClient tServer old

#print axioms lagrangian_decomposition
#print axioms switch_lagrangian

def mean (H : Finset I) (a : I → ℝ) (z : I → V) : V := ∑ i ∈ H, a i • z i

def variance (H : Finset I) (a : I → ℝ) (z : I → V) : ℝ :=
  ∑ i ∈ H, a i * ‖z i - mean H a z‖ ^ 2

/-- Aggregation interface for normalized honest weights at one admissible honest set. -/
def RobustAt (H : Finset I) (a : I → ℝ) (κ : ℝ) (agg : (I → V) → V) : Prop :=
  ∀ z, ‖agg z - mean H a z‖ ^ 2 ≤ κ * variance H a z

/-- Assumption on a rule for fixed public weights and the declared family of honest sets. -/
def RobustOn (family : Finset (Finset I)) (a : I → ℝ) (κ : ℝ)
    (agg : (I → V) → V) : Prop :=
  0 ≤ κ ∧ ∀ H ∈ family, RobustAt H (fun i => a i / ∑ j ∈ H, a j) κ agg

/-- Ambient representative of the actual orthogonal projection on the subspace. -/
def project (K : Submodule ℝ V) [K.HasOrthogonalProjection] : V →L[ℝ] V :=
  K.subtypeL.comp K.orthogonalProjection

variable (K : Submodule ℝ V) [K.HasOrthogonalProjection]

theorem project_add_complement (x : V) : project K x + project Kᗮ x = x := by
  change (K.orthogonalProjection x : V) + (Kᗮ.orthogonalProjection x : V) = x
  rw [Submodule.orthogonalProjection_orthogonal_val]; abel

private theorem project_mem (x : V) : project K x ∈ K :=
  (K.orthogonalProjection x).property

theorem project_pythagoras (x : V) : ‖project K x‖ ^ 2 + ‖project Kᗮ x‖ ^ 2 = ‖x‖ ^ 2 := by
  have he := norm_add_sq_real (project K x) (project Kᗮ x)
  rw [project_add_complement, Submodule.inner_right_of_mem_orthogonal
    (project_mem K x) (project_mem Kᗮ x)] at he
  linarith

private theorem project_nonexpansive (x : V) : ‖project K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  linarith [project_pythagoras K x, sq_nonneg ‖project Kᗮ x‖]

private theorem project_idem (x : V) : project K (project K x) = project K x :=
  (Submodule.orthogonalProjection_eq_self_iff).2 (project_mem K x)

private theorem project_mean (H : Finset I) (a : I → ℝ) (z : I → V) :
    project K (mean H a z) = mean H a (fun i => project K (z i)) := by
  simp [mean, map_sum]

theorem variance_split (H : Finset I) (a : I → ℝ) (z : I → V) :
    variance H a (fun i => project K (z i)) + variance H a (fun i => project Kᗮ (z i)) =
      variance H a z := by
  unfold variance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← project_mean, ← project_mean, ← map_sub, ← map_sub, ← mul_add, project_pythagoras]

def component (agg : (I → V) → V) (z : I → V) : V :=
  project K (agg (fun i => project K (z i)))

def componentError (H : Finset I) (a : I → ℝ) (agg : (I → V) → V) (z : I → V) : V :=
  component K agg z - project K (mean H a z)

private theorem error_mem (H : Finset I) (a : I → ℝ) (agg : (I → V) → V) (z : I → V) :
    componentError K H a agg z ∈ K :=
  K.sub_mem (project_mem K _) (project_mem K _)

theorem component_error (H : Finset I) (a : I → ℝ) {κ : ℝ} (agg : (I → V) → V)
    (hagg : RobustAt H a κ agg) (z : I → V) :
    ‖componentError K H a agg z‖ ^ 2 ≤ κ * variance H a (fun i => project K (z i)) := by
  let y := fun i => project K (z i)
  have hfix : project K (mean H a y) = project K (mean H a z) := by
    rw [← project_mean K H a z, project_idem]
  calc
    _ = ‖project K (agg y - mean H a y)‖ ^ 2 := by
      rw [map_sub, hfix]; rfl
    _ ≤ ‖agg y - mean H a y‖ ^ 2 := project_nonexpansive K _
    _ ≤ _ := hagg y

theorem ambient_error (H : Finset I) (a : I → ℝ) {κ : ℝ} (agg : (I → V) → V)
    (hagg : RobustAt H a κ agg) (z : I → V) :
    ‖component K agg z + component Kᗮ agg z - mean H a z‖ ^ 2 ≤ κ * variance H a z := by
  have heq : component K agg z + component Kᗮ agg z - mean H a z =
      componentError K H a agg z + componentError Kᗮ H a agg z := by
    unfold componentError
    nth_rw 1 [← project_add_complement K (mean H a z)]
    abel
  rw [heq, norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal
    (error_mem K H a agg z) (error_mem Kᗮ H a agg z), ← variance_split K H a z, mul_add]
  linarith [component_error K H a agg hagg z, component_error Kᗮ H a agg hagg z]

/-- Both honest and robust server objectives in displacement coordinates.
For the honest model use θ=1 and d equal to the honest report mean. -/
def serverModel (r : V → ℝ) (j σ θ : ℝ) (s d p : V) : ℝ :=
  j * r (s + p) + σ / (2 * θ) * ‖p - θ • d‖ ^ 2

theorem server_accounting (r : V → ℝ) (j σ θ : ℝ) (hθ : 0 < θ)
    (s d m p : V) :
    serverModel r j σ 1 s m p - serverModel r j σ 1 s m 0 =
      serverModel r j σ θ s d p - serverModel r j σ θ s d 0 -
        σ * (1 - θ) / (2 * θ) * ‖p‖ ^ 2 + σ * ⟪d - m, p⟫_ℝ := by
  simp only [serverModel, mul_one, one_smul, zero_sub, norm_neg, add_zero,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ,
    inner_sub_left, real_inner_comm d p, real_inner_comm m p]
  field_simp
  ring

private theorem inner_component_bound (H : Finset I) (a : I → ℝ) {κ : ℝ}
    (agg : (I → V) → V) (hagg : RobustAt H a κ agg) (z : I → V) (p : V) :
    ⟪componentError K H a agg z, project K p⟫_ℝ ≤
      Real.sqrt (κ * variance H a (fun i => project K (z i))) * ‖project K p‖ := by
  apply (real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := Real.sqrt_le_sqrt (component_error K H a agg hagg z)
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using h

private theorem error_pairing (H : Finset I) (a : I → ℝ) (agg : (I → V) → V)
    (z : I → V) (p : V) :
    ⟪component K agg z + component Kᗮ agg z - mean H a z, p⟫_ℝ =
      ⟪componentError K H a agg z, project K p⟫_ℝ +
      ⟪componentError Kᗮ H a agg z, project Kᗮ p⟫_ℝ := by
  have he : component K agg z + component Kᗮ agg z - mean H a z =
      componentError K H a agg z + componentError Kᗮ H a agg z := by
    unfold componentError
    nth_rw 1 [← project_add_complement K (mean H a z)]
    abel
  rw [he]
  nth_rw 1 [← project_add_complement K p]
  simp only [inner_add_left, inner_add_right]
  rw [Submodule.inner_right_of_mem_orthogonal (error_mem K H a agg z) (project_mem Kᗮ p),
    Submodule.inner_left_of_mem_orthogonal (project_mem K p) (error_mem Kᗮ H a agg z)]
  ring

/-- Theorem 4.3. Geometric inputs are the growth of the safeguarded model relative
to the old broadcast (Theorem 4.1) and the normal-chord estimate at that point.
The arbitrary function r specializes to the entrywise one-norm. -/
theorem component_server_descent (H : Finset I) (a : I → ℝ) {κ : ℝ}
    (agg : (I → V) → V) (hagg : RobustAt H a κ agg) (z : I → V)
    (r : V → ℝ) (j σ θ γ C : ℝ) (hσ : 0 ≤ σ) (hθ : 0 < θ) (s p : V)
    (hchord : ‖project Kᗮ p‖ ≤ C * ‖p‖ ^ 2)
    (hgrowth : let d := component K agg z + component Kᗮ agg z
      γ * ‖p‖ ^ 2 ≤ serverModel r j σ θ s d 0 - serverModel r j σ θ s d p) :
    serverModel r j σ 1 s (mean H a z) p - serverModel r j σ 1 s (mean H a z) 0 ≤
      -((γ + σ * (1 - θ) / (2 * θ)) -
        σ * C * Real.sqrt (κ * variance H a (fun i => project Kᗮ (z i)))) * ‖p‖ ^ 2 +
      σ * Real.sqrt (κ * variance H a (fun i => project K (z i))) * ‖project K p‖ := by
  let d := component K agg z + component Kᗮ agg z
  have hT := inner_component_bound K H a agg hagg z p
  have hN := (inner_component_bound Kᗮ H a agg hagg z p).trans
    (mul_le_mul_of_nonneg_left hchord (Real.sqrt_nonneg _))
  rw [server_accounting r j σ θ hθ s d, error_pairing K H a agg z]
  change γ * ‖p‖ ^ 2 ≤ serverModel r j σ θ s d 0 - serverModel r j σ θ s d p at hgrowth
  linarith only [hgrowth, mul_le_mul_of_nonneg_left (add_le_add hT hN) hσ]

/-- Strict decrease whenever the tangential honest messages agree and the normal
dispersion term is absorbed by the positive quadratic coefficient. -/
theorem strict_server_decrease (H : Finset I) (a : I → ℝ) {κ : ℝ}
    (agg : (I → V) → V) (hagg : RobustAt H a κ agg) (z : I → V)
    (r : V → ℝ) (j σ θ γ C : ℝ) (hσ : 0 ≤ σ) (hθ : 0 < θ) (s p : V)
    (hchord : ‖project Kᗮ p‖ ≤ C * ‖p‖ ^ 2)
    (hgrowth : let d := component K agg z + component Kᗮ agg z
      γ * ‖p‖ ^ 2 ≤ serverModel r j σ θ s d 0 - serverModel r j σ θ s d p)
    (hp : p ≠ 0) (hT : variance H a (fun i => project K (z i)) = 0)
    (hpos : σ * C * Real.sqrt (κ * variance H a (fun i => project Kᗮ (z i))) <
      γ + σ * (1 - θ) / (2 * θ)) :
    serverModel r j σ 1 s (mean H a z) p < serverModel r j σ 1 s (mean H a z) 0 := by
  have h := component_server_descent K H a agg hagg z r j σ θ γ C hσ hθ s p hchord hgrowth
  rw [hT] at h
  simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero] at h
  have hn := mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hpos))
    (sq_pos_of_pos (norm_pos_iff.mpr hp))
  linarith

#print axioms strict_server_decrease

#print axioms server_accounting
#print axioms component_server_descent

#print axioms switch_energy_nonincrease
#print axioms project_add_complement
#print axioms project_pythagoras
#print axioms variance_split
#print axioms component_error
#print axioms ambient_error

end Convergence.EndpointGeometry

