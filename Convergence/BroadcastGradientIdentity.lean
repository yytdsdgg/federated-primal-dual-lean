import Convergence.CurrentComposite
import Convergence.EndpointGeometry
import Mathlib.Tactic.Module

/-! The first client step is based at the new broadcast. Its KKT equation can
therefore be added to the server KKT equation in one tangent space. -/

noncomputable section
open scoped BigOperators InnerProductSpace
open Convergence.EndpointGeometry (mean project project_pythagoras)

namespace Convergence.BroadcastGradientIdentity

variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem mean_add (H : Finset I) (a : I → ℝ) (x y : I → V) :
    mean H a (fun i => x i + y i) = mean H a x + mean H a y := by
  simp [mean, smul_add, Finset.sum_add_distrib]

private theorem mean_sub (H : Finset I) (a : I → ℝ) (x y : I → V) :
    mean H a (fun i => x i - y i) = mean H a x - mean H a y := by
  simp [mean, smul_sub, Finset.sum_sub_distrib]

private theorem mean_smul (H : Finset I) (a : I → ℝ) (c : ℝ) (x : I → V) :
    mean H a (fun i => c • x i) = c • mean H a x := by
  unfold mean
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm (a i) c (x i)

private theorem mean_const (H : Finset I) (a : I → ℝ) (c : V)
    (hsum : ∑ i ∈ H, a i = 1) : mean H a (fun _ => c) = c := by
  simp [mean, ← Finset.sum_smul, hsum]

private theorem proj_contract (T : Submodule ℝ V) [T.HasOrthogonalProjection] (x : V) :
    ‖project T x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [project_pythagoras T x, sq_nonneg ‖project Tᗮ x‖]

/-- Eliminate each client's stored ambient multiplier. `s,x` are the successive
    broadcasts and `z` comprises the client endpoints stored at the first broadcast. -/
theorem multiplier_elimination (H : Finset I) (a : I → ℝ)
    (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (s x hOld hNew agg : V) (z grad π report err d : I → V) (B : I → V →L[ℝ] V)
    (σi : I → ℝ) (σ β lam η μ : ℝ) (hsum : ∑ i ∈ H, a i = 1)
    (hserver : project T ((β+lam/η) • (x-s) + lam • hOld - σ • agg) = 0)
    (hclient : ∀ i ∈ H, project T
      (grad i + (μ-lam) • hNew + π i + err i + B i (d i)) = 0)
    (hreport : ∀ i ∈ H, π i = σ • report i - σi i • (z i-s)) :
    project T (mean H a grad + μ • hNew) = project T
      (-(β+lam/η) • (x-s) + lam • (hNew-hOld) + σ • (agg - mean H a report)
        + mean H a (fun i => σi i • (z i-s) - err i - B i (d i))) := by
  let offset := fun i => σi i • (z i-s)
  let work := fun i => B i (d i)
  have hc : project T (mean H a (fun i => grad i + (μ-lam) • hNew +
      (σ • report i - offset i) + err i + work i)) = 0 := by
    unfold mean
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [map_smul, offset, work, ← hreport i hi, hclient i hi, smul_zero]
  change project T (mean H a grad + μ • hNew) = project T
    (-(β+lam/η) • (x-s) + lam • (hNew-hOld) + σ • (agg - mean H a report) +
      mean H a (fun i => offset i - err i - work i))
  simp only [mean_add, mean_sub, mean_smul, mean_const H a _ hsum,
    map_add, map_sub, map_smul] at hc ⊢
  simp only [map_add, map_sub, map_smul] at hserver
  rw [← sub_eq_zero]
  calc
    _ = (project T (mean H a grad) + (μ-lam) • project T hNew +
        (σ • project T (mean H a report) - project T (mean H a offset)) +
        project T (mean H a err) + project T (mean H a work)) +
        ((β+lam/η) • (project T x - project T s) + lam • project T hOld -
          σ • project T agg) := by module
    _ = 0 := by rw [hc, hserver, add_zero]

/-- With a common penalty, resolve the old endpoint chord into the change of
    broadcast, the new consensus residual and the inter-round endpoint difference. -/
theorem common_multiplier_elimination (H : Finset I) (a : I → ℝ)
    (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (s x hOld hNew agg : V) (z zNew grad π report err d : I → V) (B : I → V →L[ℝ] V)
    (σ β lam η μ : ℝ) (hsum : ∑ i ∈ H, a i = 1)
    (hserver : project T ((β+lam/η) • (x-s) + lam • hOld - σ • agg) = 0)
    (hclient : ∀ i ∈ H, project T
      (grad i + (μ-lam) • hNew + π i + err i + B i (d i)) = 0)
    (hreport : ∀ i ∈ H, π i = σ • report i - σ • (z i-s)) :
    project T (mean H a grad + μ • hNew) = project T
      ((σ-β-lam/η) • (x-s) + lam • (hNew-hOld) + σ • (agg - mean H a report) +
        mean H a (fun i => σ • (zNew i-x-(zNew i-z i)) - B i (d i) - err i)) := by
  rw [multiplier_elimination H a T s x hOld hNew agg z grad π report err d B
    (fun _ => σ) σ β lam η μ hsum hserver hclient hreport]
  congr 1
  let residual := fun i => σ • (zNew i-x-(zNew i-z i)) - B i (d i) - err i
  have hid : (fun i => σ • (z i-s) - err i - B i (d i)) =
      fun i => σ • (x-s) + residual i := by
    funext i
    dsimp [residual]
    module
  rw [hid, mean_add, mean_const H a _ hsum]
  change _ = _ + mean H a residual
  module

/-- A component normal at the preceding broadcast only enters the new tangent
    space through the variation of the tangent projector. -/
theorem normal_leakage (Told Tnew : Submodule ℝ V)
    [Told.HasOrthogonalProjection] [Tnew.HasOrthogonalProjection]
    (p e : V) (LT bound : ℝ) (hLT : 0 ≤ LT) (hne : project Told e = 0)
    (hvar : ‖project Tnew-project Told‖ ≤ LT * ‖p‖) (he : ‖e‖ ≤ bound) :
    ‖project Tnew e‖ ≤ LT*‖p‖*bound := by
  calc
    _ = ‖(project Tnew-project Told) e‖ := by simp [hne]
    _ ≤ ‖project Tnew-project Told‖ * ‖e‖ := (project Tnew-project Told).le_opNorm e
    _ ≤ _ := mul_le_mul hvar he (norm_nonneg _) (by positivity)

/-- A weighted vector mean is controlled by the weighted second moment.
    The identity holds at an arbitrary finite honest set with normalized weights. -/
theorem mean_norm_of_second_moment (H : Finset I) (a : I → ℝ) (z : I → V)
    {b : ℝ} (ha : ∀ i ∈ H, 0 ≤ a i) (hsum : ∑ i ∈ H, a i = 1)
    (hb : 0 ≤ b) (hbound : ∑ i ∈ H, a i * ‖z i‖^2 ≤ b^2) : ‖mean H a z‖ ≤ b := by
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  have hv := Convergence.CurrentComposite.weighted_variance_identity H a z hsum
  have hnon : 0 ≤ ∑ i ∈ H, a i * ‖z i - mean H a z‖^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  unfold mean at hnon ⊢
  linarith

omit [InnerProductSpace ℝ V] in
/-- Pass from an endpoint or metric-step bound on each honest node to the common
    second-moment bound at this round. -/
theorem second_moment_from_local_energies (H : Finset I) (a S : I → ℝ) (z : I → V)
    {c E : ℝ} (ha : ∀ i ∈ H, 0 ≤ a i) (hS : ∀ i ∈ H, 0 ≤ S i) (hE : 0 ≤ E)
    (hcase : ∀ i ∈ H, ‖z i‖ ≤ c * Real.sqrt (E*S i)) :
    ∑ i ∈ H, a i * ‖z i‖^2 ≤ (c * Real.sqrt (E * ∑ i ∈ H, a i * S i))^2 := by
  have hsum : 0 ≤ ∑ i ∈ H, a i * S i := Finset.sum_nonneg fun i hi => mul_nonneg
    (ha i hi) (hS i hi)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hE hsum), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hcase i hi))).mpr (hcase i hi)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hE (hS i hi))] at hs
  nlinarith [mul_le_mul_of_nonneg_left hs (ha i hi)]

/-- The five-term bound preceding the broadcast oracle inequality. `R` is the
    final consensus residual, `move` the endpoint difference and `work` the first
    local metric step. The normal estimate is charged at the new tangent space. -/
theorem broadcast_five_terms (H : Finset I) (a : I → ℝ)
    (Told T : Submodule ℝ V) [Told.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (G p env eT eN : V) (R move work err : I → V)
    {σ β τ LT tBound nBound endpoint localSize ω : ℝ}
    (ha : ∀ i ∈ H, 0 ≤ a i) (hsum : ∑ i ∈ H, a i = 1)
    (hσ : 0 ≤ σ) (hσβ : σ ≤ β) (hτ : 0 ≤ τ) (hτσ : τ ≤ σ)
    (hloc : 0 ≤ localSize) (hend : 0 ≤ endpoint) (hω : 0 ≤ ω) (hLT : 0 ≤ LT)
    (hG : G = project T ((σ-β-τ) • p + env + σ • (eT+eN) +
      mean H a (fun i => σ • (R i-move i) - work i - err i)))
    (henv : ‖env‖ ≤ τ*‖p‖) (hT : ‖eT‖ ≤ tBound)
    (hn : project Told eN = 0) (hN : ‖eN‖ ≤ nBound)
    (hvar : ‖project T-project Told‖ ≤ LT*‖p‖) (hθ : σ*LT*nBound ≤ β)
    (hR : ∑ i ∈ H, a i * ‖R i‖^2 ≤ (2*localSize)^2)
    (hM : ∑ i ∈ H, a i * ‖move i‖^2 ≤ endpoint^2)
    (hW : ∑ i ∈ H, a i * ‖work i‖^2 ≤ (2*σ*localSize)^2)
    (he : ∑ i ∈ H, a i * ‖project T (err i)‖^2 ≤ ω^2) :
    ‖G‖ ≤ 4*β*‖p‖ + σ*tBound + σ*endpoint + 4*σ*localSize + ω := by
  let P := project T
  have h₁ : ‖(σ-β-τ) • P p‖ ≤ (β+τ)*‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ-β-τ ≤ 0)]
    have hc := mul_le_mul_of_nonneg_left (proj_contract T p)
      (show 0 ≤ -(σ-β-τ) by linarith)
    nlinarith [mul_nonneg hσ (norm_nonneg p)]
  have h₂ := (proj_contract T env).trans henv
  have h₃ : ‖σ • P eT‖ ≤ σ*tBound := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left ((proj_contract T _).trans hT) hσ
  have h₄ : ‖σ • P eN‖ ≤ β*‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    have hnorm := normal_leakage Told T p eN LT nBound hLT hn hvar hN
    nlinarith [mul_le_mul_of_nonneg_left hnorm hσ, mul_le_mul_of_nonneg_right hθ (norm_nonneg p)]
  have hR' : ‖σ • P (mean H a R)‖ ≤ 2*σ*localSize := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    have hh := (proj_contract T _).trans (mean_norm_of_second_moment H a R ha hsum
      (by positivity) hR)
    nlinarith [mul_le_mul_of_nonneg_left hh hσ]
  have hM' : ‖σ • P (mean H a move)‖ ≤ σ*endpoint := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left ((proj_contract T _).trans
      (mean_norm_of_second_moment H a move ha hsum hend hM)) hσ
  have hW' := (proj_contract T _).trans
    (mean_norm_of_second_moment H a work ha hsum (by positivity) hW)
  have he' : ‖P (mean H a err)‖ ≤ ω := by
    have heq : P (mean H a err) = mean H a (fun i => P (err i)) := by
      simp only [mean, map_sum, map_smul]
    rw [heq]
    exact mean_norm_of_second_moment H a _ ha hsum hω he
  change ‖P env‖ ≤ _ at h₂
  change ‖P (mean H a work)‖ ≤ _ at hW'
  have hNorm (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : V) :
      ‖x₁+x₂+(x₃+x₄)+(x₅-x₆-x₇-x₈)‖ ≤
        ‖x₁‖+‖x₂‖+‖x₃‖+‖x₄‖+‖x₅‖+‖x₆‖+‖x₇‖+‖x₈‖ := by
    linarith [norm_add_le (x₁+x₂+(x₃+x₄)) (x₅-x₆-x₇-x₈),
      norm_add_le (x₁+x₂) (x₃+x₄), norm_add_le x₁ x₂, norm_add_le x₃ x₄,
      norm_sub_le (x₅-x₆-x₇) x₈, norm_sub_le (x₅-x₆) x₇, norm_sub_le x₅ x₆]
  have hid : G = (σ-β-τ) • P p + P env + (σ • P eT + σ • P eN) +
      (σ • P (mean H a R) - σ • P (mean H a move) -
        P (mean H a work) - P (mean H a err)) := by
    rw [hG]
    simp only [P, mean_sub, mean_smul, map_add, map_sub, map_smul, smul_add, smul_sub]
  rw [hid]
  have htotal := hNorm ((σ-β-τ) • P p) (P env) (σ • P eT) (σ • P eN)
    (σ • P (mean H a R)) (σ • P (mean H a move)) (P (mean H a work)) (P (mean H a err))
  nlinarith only [htotal, h₁, h₂, h₃, h₄, hR', hM', hW', he',
    mul_le_mul_of_nonneg_right (hτσ.trans hσβ) (norm_nonneg p)]

/-- The broadcast gradient bound directly from both KKT equations, the report
    definitions, oscillation of the Moreau gradient, and local/report error estimates.
    Setting `tBound = √(κ V_T)` gives the norm input of the scalar oracle budget. -/
theorem five_terms_from_kkt (H : Finset I) (a S : I → ℝ)
    (Told T : Submodule ℝ V) [Told.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (s x hOld hNew agg eT eN : V) (z zNew grad π report err d : I → V)
    (B : I → V →L[ℝ] V) {σ β lam η μ E LT tBound nBound ω : ℝ}
    (ha : ∀ i ∈ H, 0 ≤ a i) (hsum : ∑ i ∈ H, a i = 1)
    (hσ : 0 ≤ σ) (hσβ : σ ≤ β) (ht : 0 ≤ lam/η) (htσ : lam/η ≤ σ)
    (hE : 0 ≤ E) (hS : ∀ i ∈ H, 0 ≤ S i) (hLT : 0 ≤ LT) (hω : 0 ≤ ω)
    (hserver : project T ((β+lam/η) • (x-s) + lam • hOld - σ • agg) = 0)
    (hclient : ∀ i ∈ H, project T
      (grad i + (μ-lam) • hNew + π i + err i + B i (d i)) = 0)
    (hreport : ∀ i ∈ H, π i = σ • report i - σ • (z i-s))
    (hagg : agg - mean H a report = eT+eN) (hT : ‖eT‖ ≤ tBound)
    (hn : project Told eN = 0) (hN : ‖eN‖ ≤ nBound)
    (hvar : ‖project T-project Told‖ ≤ LT*‖x-s‖) (hθ : σ*LT*nBound ≤ β)
    (henv : ‖lam • (hNew-hOld)‖ ≤ (lam/η)*‖x-s‖)
    (hR : ∀ i ∈ H, ‖zNew i-x‖ ≤ 2 * Real.sqrt (E*S i))
    (hW : ∀ i ∈ H, ‖B i (d i)‖ ≤ 2*σ * Real.sqrt (E*S i))
    (he : ∑ i ∈ H, a i * ‖project T (err i)‖^2 ≤ ω^2) :
    ‖project T (mean H a grad + μ • hNew)‖ ≤ 4*β*‖x-s‖ + σ*tBound +
      σ*Real.sqrt (∑ i ∈ H, a i * ‖zNew i-z i‖^2) +
      4*σ*Real.sqrt (E*∑ i ∈ H, a i * S i) + ω := by
  have hG := common_multiplier_elimination H a T s x hOld hNew agg z zNew grad π report
    err d B σ β lam η μ hsum hserver hclient hreport
  rw [hagg] at hG
  apply broadcast_five_terms H a Told T _ (x-s) (lam • (hNew-hOld)) eT eN
    (fun i => zNew i-x) (fun i => zNew i-z i) (fun i => B i (d i)) err ha hsum hσ hσβ
    ht htσ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hω hLT hG henv hT hn hN hvar hθ
  · exact second_moment_from_local_energies H a S _ ha hS hE hR
  · rw [Real.sq_sqrt (Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _))]
  · exact second_moment_from_local_energies H a S _ ha hS hE hW
  · exact he

end Convergence.BroadcastGradientIdentity
