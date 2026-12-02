import Convergence.CurrentL1
import Convergence.MoreauBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Intrinsic Fréchet stationarity and the retracted l1 proximal residual

The Fréchet subdifferential is defined by differentiable lower test functions on the
manifold. We use cotangent vectors, which the metric identifies with tangent gradients
at the base point. The geometric input to the quantitative result is a differentiable
local retraction chart with a uniform quadratic Taylor remainder on its tangent ball.
-/

open Filter Set
open scoped Manifold Topology

namespace Convergence.IntrinsicStationarity

noncomputable section

section ManifoldSubdifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  {I : ModelWithCorners ℝ E X}

/-- Membership in the manifold Fréchet subdifferential, in cotangent coordinates. -/
def InRegularSubdiff (I : ModelWithCorners ℝ E X) (f : M → ℝ) (w : M)
    (ξ : TangentSpace I w →L[ℝ] ℝ) : Prop :=
  ∃ h : M → ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) h w ξ ∧ IsLocalMin (fun y => f y - h y) w

/-- The constant test gives intrinsic first-order stationarity at a local minimizer. -/
theorem regularSubdiff_zero_of_localMin {f : M → ℝ} {w : M} (hmin : IsLocalMin f w) :
    InRegularSubdiff I f w 0 :=
  ⟨fun _ => 0, hasMFDerivAt_const 0 w, by simpa using hmin⟩

/-- Exact positive-scaling and smooth-addition rule for the intrinsic subdifferential. -/
theorem regularSubdiff_smooth_add {r H : M → ℝ} {w : M}
    {dH ξ : TangentSpace I w →L[ℝ] ℝ} {μ : ℝ}
    (hH : HasMFDerivAt I 𝓘(ℝ, ℝ) H w dH) (hμ : 0 < μ) :
    InRegularSubdiff I (fun y => H y + μ * r y) w (dH + μ • ξ) ↔
      InRegularSubdiff I r w ξ := by
  constructor
  · rintro ⟨h, hh, hmin⟩
    refine ⟨fun y => μ⁻¹ * (h y - H y), ?_, ?_⟩
    · have hd := (hh.sub hH).const_smul μ⁻¹
      have hscale : μ⁻¹ • (dH + μ • ξ - dH) = ξ := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hscale] using hd
    · filter_upwards [hmin] with y hy
      change H w + μ * r w - h w ≤ H y + μ * r y - h y at hy
      change r w - μ⁻¹ * (h w - H w) ≤ r y - μ⁻¹ * (h y - H y)
      apply (mul_le_mul_left hμ).mp
      have hmul (z : M) :
          μ * (r z - μ⁻¹ * (h z - H z)) = H z + μ * r z - h z := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
        ring
      simpa only [hmul] using hy
  · rintro ⟨h, hh, hmin⟩
    refine ⟨fun y => H y + μ * h y, ?_, ?_⟩
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hH.add (hh.const_smul μ)
    · filter_upwards [hmin] with y hy
      change r w - h w ≤ r y - h y at hy
      change H w + μ * r w - (H w + μ * h w) ≤ H y + μ * r y - (H y + μ * h y)
      have hmul := mul_le_mul_of_nonneg_left hy hμ.le
      linarith

/-- The original problem supplies the Fréchet subgradient balancing its smooth differential. -/
theorem regularSubdiff_balance_of_localMin {r H : M → ℝ} {w : M}
    {dH : TangentSpace I w →L[ℝ] ℝ} {μ : ℝ}
    (hH : HasMFDerivAt I 𝓘(ℝ, ℝ) H w dH) (hμ : 0 < μ)
    (hmin : IsLocalMin (fun y => H y + μ * r y) w) :
    InRegularSubdiff I r w (-(μ⁻¹ • dH)) := by
  apply (regularSubdiff_smooth_add hH hμ).mp
  have hzero : dH + μ • (-(μ⁻¹ • dH)) = 0 := by
    rw [smul_neg, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, add_neg_cancel]
  rw [hzero]
  exact regularSubdiff_zero_of_localMin hmin

/-- A retraction chart transports lower tests in both directions at its origin. -/
theorem regularSubdiff_retract_iff (R : PartialHomeomorph E M)
    (h0 : (0 : E) ∈ R.source)
    (hR : HasMFDerivAt 𝓘(ℝ, E) I R (0 : E) (ContinuousLinearMap.id ℝ E))
    (hInv : MDifferentiableAt I 𝓘(ℝ, E) R.symm (R 0))
    (f : M → ℝ) (ξ : E →L[ℝ] ℝ) :
    InRegularSubdiff 𝓘(ℝ, E) (fun u => f (R u)) 0 ξ ↔
      InRegularSubdiff I f (R 0) ξ := by
  have hleft : R.symm (R 0) = 0 := R.left_inv h0
  have htarget : R.target ∈ 𝓝 (R 0) := R.open_target.mem_nhds (R.map_source h0)
  have hright : (fun y => R (R.symm y)) =ᶠ[𝓝 (R 0)] id :=
    mem_of_superset htarget fun _ hy => R.right_inv hy
  have hInvId : HasMFDerivAt I 𝓘(ℝ, E) R.symm (R 0) (ContinuousLinearMap.id ℝ E) := by
    have hRatInv :
        HasMFDerivAt 𝓘(ℝ, E) I R (R.symm (R 0)) (ContinuousLinearMap.id ℝ E) := by
      rw [hleft]
      exact hR
    have hcomp := (hRatInv.comp (R 0) hInv.hasMFDerivAt).congr_of_eventuallyEq hright.symm
    have heq := hasMFDerivAt_unique hcomp (hasMFDerivAt_id (I := I) (R 0))
    apply hInv.hasMFDerivAt.congr_mfderiv
    simpa only [ContinuousLinearMap.id_comp] using heq
  constructor
  · rintro ⟨h, hh, hmin⟩
    refine ⟨h ∘ R.symm, ?_, ?_⟩
    · have hhat : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h (R.symm (R 0)) ξ := by
        rw [hleft]
        exact hh
      simpa only [ContinuousLinearMap.comp_id] using hhat.comp (R 0) hInvId
    · have hm : IsLocalMin (fun u => f (R u) - h u) (R.symm (R 0)) := by
        rw [hleft]
        exact hmin
      have hmc := hm.comp_continuous hInv.continuousAt
      filter_upwards [hmc, hright] with y hy hyright
      change f (R (R.symm (R 0))) - h (R.symm (R 0)) ≤
        f (R (R.symm y)) - h (R.symm y) at hy
      change f (R 0) - h (R.symm (R 0)) ≤ f y - h (R.symm y)
      change R (R.symm y) = y at hyright
      simpa only [hleft, hyright] using hy
  · rintro ⟨h, hh, hmin⟩
    refine ⟨h ∘ R, ?_, hmin.comp_continuous hR.continuousAt⟩
    simpa only [ContinuousLinearMap.comp_id] using hh.comp (0 : E) hR

end ManifoldSubdifferential

section RetractedModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
  {I : ModelWithCorners ℝ E X}

/-- The proximal objective on the tangent space, with the regularizer pulled back by retraction. -/
def model (dH : E →L[ℝ] ℝ) (pullback : E → ℝ) (μ β : ℝ) (u : E) : ℝ :=
  dH u + β / 2 * ‖u‖ ^ 2 + μ * pullback u

/-- The model at zero has the same subdifferential as the original objective at the base point. -/
theorem regularSubdiff_model_iff (R : PartialHomeomorph E M)
    (h0 : (0 : E) ∈ R.source)
    (hR : HasMFDerivAt 𝓘(ℝ, E) I R (0 : E) (ContinuousLinearMap.id ℝ E))
    (hInv : MDifferentiableAt I 𝓘(ℝ, E) R.symm (R 0))
    {r H : M → ℝ} {dH : E →L[ℝ] ℝ} {μ β : ℝ}
    (hH : HasMFDerivAt I 𝓘(ℝ, ℝ) H (R 0) dH) (hμ : 0 < μ)
    (ξ : E →L[ℝ] ℝ) :
    InRegularSubdiff 𝓘(ℝ, E) (model dH (fun u => r (R u)) μ β) 0 ξ ↔
      InRegularSubdiff I (fun y => H y + μ * r y) (R 0) ξ := by
  have hnorm : HasFDerivAt (fun u : E => ‖u‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_id (0 : E)).norm_sq
  have hquad : HasFDerivAt (fun u : E => β / 2 * ‖u‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using hnorm.const_mul (β / 2)
  have hsmooth : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun u => dH u + β / 2 * ‖u‖ ^ 2) (0 : E) dH := by
    simpa using (dH.hasFDerivAt.add hquad).hasMFDerivAt
  have hξ : dH + μ • (μ⁻¹ • (ξ - dH)) = ξ := by
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    abel
  rw [← hξ]
  exact (regularSubdiff_smooth_add hsmooth hμ).trans
    ((regularSubdiff_retract_iff R h0 hR hInv r _).trans
      (regularSubdiff_smooth_add hH hμ).symm)

/-- A convex tangent model attains its global minimum at a Fréchet-stationary zero step. -/
theorem isMinOn_zero_of_regularSubdiff {q : E → ℝ} {S : Set E}
    (hc : ConvexOn ℝ S q) (h0 : 0 ∈ S)
    (hs : InRegularSubdiff 𝓘(ℝ, E) q 0 0) :
    IsMinOn q S 0 := by
  obtain ⟨h, hh, hmin⟩ := hs
  intro u hu
  have hline : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hcurve : HasDerivAt (fun t : ℝ => h (t • u)) 0 0 := by
    have hh0 : HasFDerivAt h (0 : E →L[ℝ] ℝ) ((0 : ℝ) • u) := by
      simpa only [zero_smul] using hh.hasFDerivAt
    simpa only [ContinuousLinearMap.zero_apply, Function.comp_def] using
      hh0.comp_hasDerivAt (0 : ℝ) hline
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), q 0 - h 0 ≤ q (t • u) - h (t • u) := by
    have hmin' : IsLocalMin (fun x => q x - h x) ((0 : ℝ) • u) := by
      simpa only [zero_smul] using hmin
    have hcomp := hline.continuousAt.eventually hmin'
    have hright := hcomp.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [zero_smul] using hright
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (h (t • u) - h 0) / t ≤ q u - q 0 := by
    filter_upwards [hnear, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht h01
    have hsegment := hc.2 h0 hu (sub_nonneg.mpr h01.2.le) h01.1.le (by ring)
    simp only [smul_zero, zero_add, smul_eq_mul] at hsegment
    apply (div_le_iff₀ h01.1).2
    nlinarith only [ht, hsegment]
  have htend : Tendsto (fun t : ℝ => (h (t • u) - h 0) / t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hcurve.tendsto_slope_zero_right
  exact sub_nonneg.mp (le_of_tendsto htend hbound)

private theorem norm_sq_weighted {u v : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 =
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- Two-point quadratic Taylor error for the ambient realization of a retraction. -/
def HasQuadraticRemainderOn {n : ℕ} (Z : E → CurrentL1.Vec n) (S : Set E)
    (L : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ‖Z v - Z u - fderiv ℝ Z u (v - u)‖ ≤ L / 2 * ‖v - u‖ ^ 2

/-- Entrywise l1 composed with a curved retraction loses at most sqrt(n) times its Taylor bound. -/
theorem model_strongConvexOn {n : ℕ} {Z : E → CurrentL1.Vec n} {S : Set E}
    {dH : E →L[ℝ] ℝ} {μ β L : ℝ} (hS : Convex ℝ S) (hμ : 0 ≤ μ)
    (hTaylor : HasQuadraticRemainderOn Z S L) :
    StrongConvexOn S (β - μ * Real.sqrt (n : ℝ) * L)
      (model dH (fun u => CurrentL1.l1 (Z u)) μ β) := by
  refine ⟨hS, ?_⟩
  intro u hu v hv a b ha hb hab
  let p := a • u + b • v
  have hp : p ∈ S := hS hu hv ha hb hab
  have huDiff : u - p = b • (u - v) := by
    calc
      _ = (a + b) • u - (a • u + b • v) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub]; abel
  have hvDiff : v - p = a • (v - u) := by
    calc
      _ = (a + b) • v - (a • u + b • v) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub]; abel
  have hdirections : a • (u - p) + b • (v - p) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self p
  have hcancel :
      a • (Z u - Z p - fderiv ℝ Z p (u - p)) +
        b • (Z v - Z p - fderiv ℝ Z p (v - p)) = a • Z u + b • Z v - Z p := by
    calc
      _ = (a • Z u + b • Z v) - (a • Z p + b • Z p) -
          (a • fderiv ℝ Z p (u - p) + b • fderiv ℝ Z p (v - p)) := by
            simp only [smul_sub]
            abel
      _ = _ := by
        rw [← map_smul, ← map_smul, ← map_add, hdirections, map_zero, sub_zero,
          ← add_smul, hab, one_smul]
  have hchord : ‖Z p - (a • Z u + b • Z v)‖ ≤ L / 2 * a * b * ‖u - v‖ ^ 2 := by
    rw [norm_sub_rev, ← hcancel]
    calc
      _ ≤ ‖a • (Z u - Z p - fderiv ℝ Z p (u - p))‖ +
          ‖b • (Z v - Z p - fderiv ℝ Z p (v - p))‖ := norm_add_le _ _
      _ ≤ a * (L / 2 * ‖u - p‖ ^ 2) + b * (L / 2 * ‖v - p‖ ^ 2) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hTaylor p hp u hu) ha)
          (mul_le_mul_of_nonneg_left (hTaylor p hp v hv) hb)
      _ = _ := by
        rw [huDiff, hvDiff, norm_smul, norm_smul, Real.norm_of_nonneg hb,
          Real.norm_of_nonneg ha, norm_sub_rev v u]
        obtain rfl := eq_sub_of_add_eq hab
        ring
  have hlip := (CurrentL1.l1_sub_le (Z p) (a • Z u + b • Z v)).trans
    (mul_le_mul_of_nonneg_left hchord (Real.sqrt_nonneg (n : ℝ)))
  have hconvex := (CurrentL1.l1_convex (n := n)).2 (mem_univ (Z u)) (mem_univ (Z v)) ha hb hab
  simp only [smul_eq_mul] at hconvex
  have hpenalty :
      μ * CurrentL1.l1 (Z p) ≤
        μ * (a * CurrentL1.l1 (Z u) + b * CurrentL1.l1 (Z v) +
          Real.sqrt (n : ℝ) * (L / 2 * a * b * ‖u - v‖ ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hμ
    linarith only [hlip, hconvex]
  have hlin : dH p = a * dH u + b * dH v := by simp [p]
  have hnorm := norm_sq_weighted (u := u) (v := v) ha hb hab
  change dH p + β / 2 * ‖p‖ ^ 2 + μ * CurrentL1.l1 (Z p) ≤
    a * model dH (fun x => CurrentL1.l1 (Z x)) μ β u +
      b * model dH (fun x => CurrentL1.l1 (Z x)) μ β v -
        a * b * ((β - μ * Real.sqrt (n : ℝ) * L) / 2 * ‖u - v‖ ^ 2)
  rw [hlin, show ‖p‖ ^ 2 = _ from hnorm]
  unfold model
  linarith only [hpenalty]

/-- The retracted l1 proximal step is uniquely defined and its residual vanishes
exactly at intrinsic Fréchet-stationary points. A local minimizer of the original
objective supplies the balancing manifold subgradient and has zero residual. -/
theorem retractedL1_stationarity [FiniteDimensional ℝ E] {n : ℕ}
    (R : PartialHomeomorph E M) (ι : M → CurrentL1.Vec n) (H : M → ℝ)
    {dH : E →L[ℝ] ℝ} {μ β ρ L : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hβ : μ * Real.sqrt (n : ℝ) * L < β)
    (hι : Continuous ι) (hBall : Metric.closedBall (0 : E) ρ ⊆ R.source)
    (hR : HasMFDerivAt 𝓘(ℝ, E) I R (0 : E) (ContinuousLinearMap.id ℝ E))
    (hInv : MDifferentiableAt I 𝓘(ℝ, E) R.symm (R 0))
    (hH : HasMFDerivAt I 𝓘(ℝ, ℝ) H (R 0) dH)
    (hTaylor : HasQuadraticRemainderOn (fun u => ι (R u)) (Metric.closedBall 0 ρ) L) :
    let r : M → ℝ := fun y => CurrentL1.l1 (ι y)
    let Φ : M → ℝ := fun y => H y + μ * r y
    let q := model dH (fun u => r (R u)) μ β
    let B := Metric.closedBall (0 : E) ρ
    (∃! d, d ∈ B ∧ IsMinOn q B d) ∧
      (∀ d ∈ B, IsMinOn q B d → (β * ‖d‖ = 0 ↔ InRegularSubdiff I Φ (R 0) 0)) ∧
      (IsLocalMin Φ (R 0) →
        InRegularSubdiff I r (R 0) (-(μ⁻¹ • dH)) ∧
          ∀ d ∈ B, IsMinOn q B d → β * ‖d‖ = 0) := by
  let r : M → ℝ := fun y => CurrentL1.l1 (ι y)
  let Φ : M → ℝ := fun y => H y + μ * r y
  let q := model dH (fun u => r (R u)) μ β
  let B := Metric.closedBall (0 : E) ρ
  change (∃! d, d ∈ B ∧ IsMinOn q B d) ∧
    (∀ d ∈ B, IsMinOn q B d → (β * ‖d‖ = 0 ↔ InRegularSubdiff I Φ (R 0) 0)) ∧
    (IsLocalMin Φ (R 0) →
      InRegularSubdiff I r (R 0) (-(μ⁻¹ • dH)) ∧
        ∀ d ∈ B, IsMinOn q B d → β * ‖d‖ = 0)
  have h0 : (0 : E) ∈ B := Metric.mem_closedBall_self hρ.le
  have hβpos : 0 < β :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg hμ.le (Real.sqrt_nonneg _)) hL) hβ
  have hstrong : StrongConvexOn B (β - μ * Real.sqrt (n : ℝ) * L) q :=
    model_strongConvexOn (convex_closedBall (0 : E) ρ) hμ.le hTaylor
  have hstrict := hstrong.strictConvexOn (sub_pos.mpr hβ)
  have hl1lip : LipschitzWith ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩ (@CurrentL1.l1 n) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using CurrentL1.l1_lipschitz x y
  have hpull : ContinuousOn (fun u : E => r (R u)) B :=
    (hl1lip.continuous.comp hι).comp_continuousOn (R.continuousOn.mono hBall)
  have hquad : Continuous (fun u : E => β / 2 * ‖u‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hqcont : ContinuousOn q B := by
    unfold q model
    exact (dH.continuous.add hquad).continuousOn.add (continuous_const.continuousOn.mul hpull)
  obtain ⟨d, hd, hdmin⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMinOn ⟨0, h0⟩ hqcont
  have hsame : InRegularSubdiff 𝓘(ℝ, E) q 0 0 ↔ InRegularSubdiff I Φ (R 0) 0 :=
    regularSubdiff_model_iff R (hBall h0) hR hInv hH hμ 0
  have hzero (u : E) (hu : u ∈ B) (humin : IsMinOn q B u) :
      β * ‖u‖ = 0 ↔ InRegularSubdiff I Φ (R 0) 0 := by
    constructor
    · intro h
      have hEq : u = 0 := norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hβpos.ne')
      subst u
      exact hsame.mp (regularSubdiff_zero_of_localMin
        (humin.isLocalMin (Metric.closedBall_mem_nhds 0 hρ)))
    · intro h
      have hmin0 := isMinOn_zero_of_regularSubdiff hstrict.convexOn h0 (hsame.mpr h)
      have hEq := hstrict.eq_of_isMinOn humin hmin0 hu h0
      simp [hEq]
  refine ⟨⟨d, ⟨hd, hdmin⟩, fun u hu => hstrict.eq_of_isMinOn hu.2 hdmin hu.1 hd⟩, hzero, ?_⟩
  intro hmin
  refine ⟨regularSubdiff_balance_of_localMin hH hμ hmin, fun u hu hminu => ?_⟩
  exact (hzero u hu hminu).mpr (regularSubdiff_zero_of_localMin hmin)

/-- Quadratic growth from a strongly convex minimum, including a boundary minimum. -/
theorem strongConvex_minimum_gap {q : E → ℝ} {S : Set E} {m : ℝ} {d u : E}
    (hconv : StrongConvexOn S m q) (hd : d ∈ S) (hu : u ∈ S)
    (hmin : IsMinOn q S d) : m / 2 * ‖u - d‖ ^ 2 ≤ q u - q d := by
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      m / 2 * (1 - t) * ‖u - d‖ ^ 2 ≤ q u - q d := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hsum : (1 - t) + t = 1 := by ring
    have hp : q d ≤ q ((1 - t) • d + t • u) := hmin (hconv.1 hd hu hsub ht.1.le hsum)
    have hseg := hconv.2 hd hu hsub ht.1.le hsum
    simp only [smul_eq_mul, norm_sub_rev d u] at hseg
    apply le_of_mul_le_mul_right _ ht.1
    nlinarith only [hp, hseg]
  have hcont : Continuous (fun t : ℝ => m / 2 * (1 - t) * ‖u - d‖ ^ 2) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const
  have htend := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa using le_of_tendsto htend hbound

/-- Young's inequality with the explicit curvature margin `m = β - curvature`. -/
theorem retractedMoreau_weighted_bound {β m g μ gap n η d : ℝ}
    (hβ : 0 ≤ β) (hm : 0 < m) (hμ : 0 ≤ μ) (hgap : gap ≤ n * η / 4)
    (hmodel : m * d ^ 2 ≤ g * d + μ * gap) :
    (β * d) ^ 2 ≤ (β / m) ^ 2 * g ^ 2 + (β / m) * β * μ * n * η / 2 := by
  have hscaled := mul_le_mul_of_nonneg_left hmodel (show 0 ≤ β ^ 2 / m by positivity)
  have hfactor : β ^ 2 / m * (m * d ^ 2) = (β * d) ^ 2 := by
    field_simp [hm.ne']
    ring
  rw [hfactor] at hscaled
  have hlinear : β ^ 2 / m * (g * d + μ * gap) =
      (β / m) * g * (β * d) + (β / m) * β * μ * gap := by ring
  rw [hlinear] at hscaled
  have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (β / m) * β * μ by positivity)
  nlinarith only [hscaled, hgap', sq_nonneg (β * d - (β / m) * g)]

/-- Retracted Moreau bridge from strong convexity and the lower model gap supplied by
the Moreau support inequality and the retraction remainder. -/
theorem retractedMoreau_squared_bound {q : E → ℝ} {S : Set E} {d : E}
    {β curvature g μ gap n η : ℝ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (hmargin : 2 * curvature ≤ β) (hgap : gap ≤ n * η / 4)
    (hconv : StrongConvexOn S (β - curvature) q) (h0 : (0 : E) ∈ S)
    (hd : d ∈ S) (hmin : IsMinOn q S d)
    (hlower : -g * ‖d‖ + (β - curvature) / 2 * ‖d‖ ^ 2 - μ * gap ≤ q d - q 0) :
    (β * ‖d‖) ^ 2 ≤ 4 * g ^ 2 + β * μ * n * η := by
  have hgrowth := strongConvex_minimum_gap hconv hd h0 hmin
  simp only [zero_sub, norm_neg] at hgrowth
  have hmodel : (β - curvature) * ‖d‖ ^ 2 ≤ g * ‖d‖ + μ * gap := by
    linarith only [hgrowth, hlower]
  have hhalf : β / 2 ≤ β - curvature := by linarith only [hmargin]
  have hscaled := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hhalf (sq_nonneg ‖d‖)).trans hmodel)
    (show 0 ≤ 2 * β by positivity)
  have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * β * μ by positivity)
  nlinarith only [hscaled, hgap', sq_nonneg (β * ‖d‖ - 2 * g)]

open scoped InnerProductSpace

/-- From the two-point retraction estimate to the squared residual for the concrete
    retracted l1 model. The smooth gradient is identified by its action on tangent vectors. -/
theorem retracted_l1_moreau_bridge {n : ℕ} (Z : E → CurrentL1.Vec n)
    (dH : E →L[ℝ] ℝ) (G d : E) {S : Set E} {μ β η L : ℝ}
    (hS : Convex ℝ S) (h0 : (0:E) ∈ S) (hd : d ∈ S)
    (hμ : 0 ≤ μ) (hη : 0 < η) (hβ : 0 ≤ β) (hmargin : 2*(μ*Real.sqrt n*L) ≤ β)
    (ht : HasQuadraticRemainderOn Z S L)
    (hgrad : ∀ u, ⟪G, u⟫_ℝ = dH u +
      μ * ⟪MoreauBounds.clippedVector (Z 0) η, fderiv ℝ Z 0 u⟫_ℝ)
    (hmin : IsMinOn (model dH (fun u => CurrentL1.l1 (Z u)) μ β) S d) :
    (β*‖d‖)^2 ≤ 4*‖G‖^2 + β*μ*n*η := by
  let v := MoreauBounds.clippedVector (Z 0) η
  let t := fderiv ℝ Z 0 d
  have hlin : CurrentL1.l1 (Z 0) + ⟪v,t⟫_ℝ - n*η/4 ≤ CurrentL1.l1 (Z 0+t) := by
    have hpair := MoreauBounds.clipped_dual_feasible (Z 0) (Z 0+t) η hη
    have hgap := (MoreauBounds.clipped_gap_bound (Z 0) η hη).2
    rw [inner_add_right] at hpair
    change ⟪v,Z 0⟫_ℝ + ⟪v,t⟫_ℝ ≤ _ at hpair
    change CurrentL1.l1 (Z 0) - ⟪v,Z 0⟫_ℝ ≤ (n:ℝ)*η/4 at hgap
    linarith only [hpair,hgap]
  have herr : ‖(Z 0 + t) - Z d‖ ≤ L/2 * ‖d‖^2 := by
    rw [norm_sub_rev, show Z d - (Z 0+t) = Z d - Z 0 - t by abel]
    simpa only [sub_zero,t] using ht 0 h0 d hd
  have hlip := (CurrentL1.l1_sub_le (Z 0+t) (Z d)).trans
    (mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg _))
  have hforce := (abs_le.mp (abs_real_inner_le_norm G d)).1
  have hslope : dH d + μ*⟪v,t⟫_ℝ = ⟪G,d⟫_ℝ := (hgrad d).symm
  apply retractedMoreau_squared_bound (gap := n*η/4) hβ hμ hmargin le_rfl
    (model_strongConvexOn hS hμ ht) h0 hd hmin
  simp only [model, map_zero, norm_zero, zero_pow, mul_zero, add_zero, zero_add]
  nlinarith only [hforce, hslope, mul_le_mul_of_nonneg_left hlin hμ,
    mul_le_mul_of_nonneg_left hlip hμ]

end RetractedModel

end

end Convergence.IntrinsicStationarity
