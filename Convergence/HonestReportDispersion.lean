import Convergence.CurrentComposite
import Convergence.EndpointGeometry

/-! Weighted tangent-report dispersion at a broadcast point. All sums run over
the fixed honest set. The per-client tracking estimate comes from the last local
step; the common Moreau gradient cancels when comparing to a single center. -/

noncomputable section
open scoped BigOperators InnerProductSpace
open Convergence.EndpointGeometry (mean variance project)

namespace Convergence.HonestReportDispersion

variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The weighted mean minimizes the squared distances to a common center. -/
theorem variance_le_at_center (H : Finset I) (a : I → ℝ) (x : I → V) (center : V)
    (hsum : ∑ i ∈ H, a i = 1) :
    variance H a x ≤ ∑ i ∈ H, a i * ‖x i - center‖ ^ 2 := by
  unfold variance mean
  rw [CurrentComposite.weighted_variance_identity H a x hsum,
    CurrentComposite.weighted_centered_square H a x center, hsum]
  have h := sq_nonneg ‖(∑ i ∈ H, a i • x i) - center‖
  rw [norm_sub_sq_real] at h
  linarith

/-- Restoring the server's public penalty multiplies report variance by its square. -/
theorem scaled_variance (H : Finset I) (a : I → ℝ) (x : I → V) (σ : ℝ) :
    variance H a (fun i => σ • x i) = σ ^ 2 * variance H a x := by
  have hm : mean H a (fun i => σ • x i) = σ • mean H a x := by
    unfold mean
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm (a i) σ (x i)
  unfold variance
  rw [hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Per-client broadcast tracking from the report identity and the multiplier
    representation given by the last local KKT equation. `width` is the square
    root of the sum of squared local tangent steps and `k` the square root of E. -/
theorem last_step_report_tracking (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (m offset π grad batch v n h : V) {σ k width dist L variation b : ℝ}
    (hσ : 0 ≤ σ) (hk : 1 ≤ k) (hw : 0 ≤ width) (hd : 0 ≤ dist)
    (hcurv : L + variation*σ ≤ σ/64)
    (hreport : σ • m = σ • offset + π)
    (hdual : π = -batch - v + n + σ • h)
    (hoff : ‖offset‖ ≤ 2*k*width) (hy : dist ≤ 2*k*width)
    (hbatch : ‖grad-batch‖ ≤ b+L*dist)
    (hv : ‖v‖ ≤ σ/8*width) (hn : ‖project T n‖ ≤ variation*σ*dist)
    (hh : ‖h‖ ≤ width/32) :
    ‖σ • project T m + project T grad‖ ≤ b + 3*k*σ*width := by
  let P := project T
  have hP (x : V) : ‖P x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [Convergence.EndpointGeometry.project_pythagoras T x, sq_nonneg ‖project Tᗮ x‖]
  have heq : σ • P m + P grad =
      σ • P offset + P (grad-batch) - P v + P n + σ • P h := by
    have hp := congrArg (fun x : V => P x) hreport
    rw [hdual] at hp
    simp only [map_smul, map_add, map_sub, map_neg] at hp ⊢
    rw [hp]
    abel
  have normsum (x₁ x₂ x₃ x₄ x₅ : V) :
      ‖x₁+x₂-x₃+x₄+x₅‖ ≤ ‖x₁‖+‖x₂‖+‖x₃‖+‖x₄‖+‖x₅‖ := by
    linarith [norm_add_le (x₁+x₂-x₃+x₄) x₅, norm_add_le (x₁+x₂-x₃) x₄,
      norm_sub_le (x₁+x₂) x₃, norm_add_le x₁ x₂]
  change ‖σ • P m + P grad‖ ≤ _
  rw [heq]
  have hnorm := normsum (σ • P offset) (P (grad-batch)) (P v) (P n) (σ • P h)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ] at hnorm
  have hc : (L+variation*σ)*dist ≤ (σ/64)*(2*k*width) :=
    mul_le_mul hcurv hy hd (by positivity)
  have hlast : σ*width ≤ k*σ*width := by
    nlinarith [mul_le_mul_of_nonneg_right hk (mul_nonneg hσ hw)]
  have hoff' := mul_le_mul_of_nonneg_left ((hP offset).trans hoff) hσ
  have hh' := mul_le_mul_of_nonneg_left ((hP h).trans hh) hσ
  change ‖P n‖ ≤ _ at hn
  nlinarith [(hP (grad-batch)).trans hbatch, (hP v).trans hv,
    mul_nonneg hσ hw]

/-- The variance of the normalized reports obeys the finite-data bound with
    constants 3 and 27. The heterogeneity input involves the original honest
    loss gradients alone. No bound on the common envelope gradient is required. -/
theorem tangent_report_dispersion (H : Finset I) (a : I → ℝ)
    (T : Submodule ℝ V) [T.HasOrthogonalProjection] (report grad : I → V) (common : V)
    (b S : I → ℝ) {σ E ζ : ℝ} (ha : ∀ i ∈ H, 0 ≤ a i) (hsum : ∑ i ∈ H, a i = 1)
    (hE : 0 ≤ E) (hS : ∀ i ∈ H, 0 ≤ S i)
    (htrack : ∀ i ∈ H, ‖σ • project T (report i) + project T (grad i + common)‖ ≤
      b i + 3 * Real.sqrt E * σ * Real.sqrt (S i))
    (hζ : ∑ i ∈ H, a i * ‖project T (grad i - mean H a grad)‖ ^ 2 ≤ ζ ^ 2) :
    σ ^ 2 * variance H a (fun i => project T (report i)) ≤
      3 * (ζ ^ 2 + ∑ i ∈ H, a i * (b i)^2) + 27*E*σ^2*(∑ i ∈ H, a i * S i) := by
  let center := -(project T (mean H a grad) + project T common)
  let gap (i : I) := project T (grad i - mean H a grad)
  have hi (i : I) (hi : i ∈ H) :
      ‖σ • project T (report i) - center‖^2 ≤
        3 * (‖gap i‖^2 + (b i)^2) + 27 * E * σ^2 * S i := by
    have hid : σ • project T (report i) - center =
        (σ • project T (report i) + project T (grad i + common)) - gap i := by
      simp only [center, gap, map_sub, map_add]
      abel
    have hnorm := norm_sub_le
      (σ • project T (report i) + project T (grad i + common)) (gap i)
    rw [← hid] at hnorm
    have hle := hnorm.trans (add_le_add_right (htrack i hi) _)
    have hsq := mul_self_le_mul_self (norm_nonneg _) hle
    let drift := 3 * Real.sqrt E * σ * Real.sqrt (S i)
    have hsum3 : (b i + drift + ‖gap i‖)^2 ≤ 3 * (‖gap i‖^2 + (b i)^2 + drift^2) := by
      nlinarith [sq_nonneg (b i - drift), sq_nonneg (drift - ‖gap i‖), sq_nonneg (‖gap i‖ - b i)]
    have hdrift : drift^2 = 9 * E * σ^2 * S i := by
      simp only [drift, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt (hS i hi)]
      ring
    change _ * _ ≤ (b i + drift + ‖gap i‖) * (b i + drift + ‖gap i‖) at hsq
    nlinarith
  rw [← scaled_variance H a (fun i => project T (report i)) σ]
  calc
    _ ≤ ∑ i ∈ H, a i * ‖σ • project T (report i) - center‖^2 :=
      variance_le_at_center H a _ center hsum
    _ ≤ ∑ i ∈ H, a i * (3*(‖gap i‖^2+(b i)^2) + 27*E*σ^2*S i) :=
      Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left (hi i h) (ha i h)
    _ = 3 * ((∑ i ∈ H, a i * ‖gap i‖^2) + ∑ i ∈ H, a i * (b i)^2) +
        27*E*σ^2*(∑ i ∈ H, a i * S i) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      change (∑ i ∈ H, a i * ‖gap i‖^2) ≤ ζ^2 at hζ
      linarith

end Convergence.HonestReportDispersion
