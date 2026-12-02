import Convergence.PaperObjects
import Convergence.ServerGrowth
import Mathlib.Topology.Order.Compact

/-! The nonsmooth server problem with the paper's damping and finite-dimensional
entrywise ℓ¹ penalty. The geometric inputs are the normal-chord estimate and
the constrained Fermat rule at a minimizer. -/

noncomputable section
open scoped InnerProductSpace
namespace Convergence.ManifoldGrowthAudit
open CurrentL1 PaperObjects

/-- A supporting vector for which the first-order residual is normal. -/
def Stationary {n : ℕ} (N : Vec n → Submodule ℝ (Vec n)) (c : Vec n)
    (lam t : ℝ) (x : Vec n) : Prop :=
  ∃ v, CurrentComposite.IsSubgradient l1 x v ∧ x - c + t • (lam • v) ∈ N x

/-- The implemented damping, including the zero-denominator case, enforces the radius budget. -/
theorem damping_radius {n : ℕ} (s d : Vec n) (lam σ τ R : ℝ)
    (hl : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 < τ) (hR : 0 < R) :
    let θ := serverDamping lam σ τ R d
    0 < θ ∧ ‖s - (s + θ • d)‖ + 3 * (θ / σ) * (lam * Real.sqrt n) ≤ R := by
  let D := ‖d‖ + 3 * lam * Real.sqrt n / σ
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hs : 0 < serverDamping lam σ τ R d ∧ serverDamping lam σ τ R d * D ≤ R := by
    change 0 < (if D = 0 then τ else min τ (R / D)) ∧ _ 
    by_cases hz : D = 0
    · simp [hz, hτ, hR.le]
    · have hp := lt_of_le_of_ne hd (Ne.symm hz)
      change 0 < (if D = 0 then τ else min τ (R / D)) ∧ (if D = 0 then τ else min τ (R / D)) * D ≤ R
      simp only [hz, if_false]
      exact ⟨lt_min hτ (div_pos hR hp), (le_div_iff₀ hp).mp (min_le_right _ _)⟩
  dsimp only
  refine ⟨hs.1, ?_⟩
  rw [show s - (s + serverDamping lam σ τ R d • d) = -(serverDamping lam σ τ R d • d) by abel,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
  calc
    _ = serverDamping lam σ τ R d * D := by dsimp [D]; ring
    _ ≤ R := hs.2

private theorem scale_model {n : ℕ} (c w : Vec n) (lam t : ℝ) (ht : 0 < t) :
    t * serverModel c lam t w = ‖w-c‖^2/2 + t*lam*l1 w := by
  unfold serverModel
  field_simp
  ring

/-- At a stationary point in the broadcast sublevel set, the normal-chord bound
gives global quadratic growth for the actual objective. -/
theorem sublevel_stationary_growth {n : ℕ} (M : Set (Vec n)) (N : Vec n → Submodule ℝ (Vec n))
    (s c x : Vec n) (lam t C R : ℝ) (hl : 0 ≤ lam) (ht : 0 < t) (hC : 0 ≤ C)
    (hbudget : ‖s-c‖ + 3*t*(lam*Real.sqrt n) ≤ R)
    (hlevel : serverModel c lam t x ≤ serverModel c lam t s)
    (hstation : Stationary N c lam t x) (hx : x ∈ M)
    (hchord : ∀ p ∈ M, ∀ w ∈ M, ∀ a ∈ N p,
      |⟪a, w-p⟫_ℝ| ≤ C * ‖a‖ * ‖w-p‖^2) :
    ∀ w ∈ M, (1-2*C*R)/(2*t)*‖w-x‖^2 ≤ serverModel c lam t w - serverModel c lam t x := by
  obtain ⟨v,hv,hn⟩ := hstation
  have hscaled := mul_le_mul_of_nonneg_left hlevel ht.le
  rw [scale_model _ _ _ _ ht, scale_model _ _ _ _ ht] at hscaled
  have hlev := ServerGrowth.l1_level_radius x s c ht.le hl hscaled
  have hv' := subgradient_norm x v hv
  have hres := norm_add_le (x-c) (t • (lam • v))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg hl] at hres
  have hr : ‖x-c+t • (lam • v)‖ ≤ R := by
    nlinarith only [hres, hlev, hbudget, mul_le_mul_of_nonneg_left hv' (mul_nonneg ht.le hl)]
  intro w hw
  have hsupport : ⟪lam • v,w-x⟫_ℝ ≤ lam*l1 w - lam*l1 x := by
    rw [real_inner_smul_left]; linarith [mul_le_mul_of_nonneg_left (hv w) hl]
  have hnormal := (abs_le.mp (hchord x hx w hw _ hn)).1
  have hraw := ServerGrowth.server_growth x w c (lam • v) (fun y => lam*l1 y) ht.le hsupport (by
    simpa only [neg_mul] using hnormal)
  have hcoef := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC) (sq_nonneg ‖w-x‖)
  apply (mul_le_mul_left ht).mp
  rw [mul_sub, scale_model _ _ _ _ ht, scale_model _ _ _ _ ht]
  have he : t*((1-2*C*R)/(2*t)*‖w-x‖^2) = (1/2-C*R)*‖w-x‖^2 := by field_simp; ring
  rw [he]
  nlinarith only [hraw, hcoef]

/-- The ℓ¹ objective is continuous, so compactness supplies the minimizer to which
the constrained Fermat rule is applied. -/
private theorem continuous_server {n : ℕ} (c : Vec n) (lam t : ℝ) :
    Continuous (serverModel c lam t) := by
  have hL : LipschitzWith ⟨Real.sqrt n, Real.sqrt_nonneg _⟩ (@l1 n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, dist_eq_norm] using l1_lipschitz x y
  exact (continuous_const.mul hL.continuous).add
    (((continuous_id.sub continuous_const).norm.pow 2).div_const _)

/-- Global existence, quadratic growth, uniqueness, and identification of every
stationary point below the broadcast value. Only the two geometric interfaces
(normal chord and the Fermat certificate at a minimizer) are supplied. -/
theorem server_growth_of_geometry {n : ℕ} (M : Set (Vec n)) (N : Vec n → Submodule ℝ (Vec n))
    (s d : Vec n) (lam σ τ R C : ℝ) (hcompact : IsCompact M) (hs : s ∈ M)
    (hl : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 < τ) (hR : 0 < R) (hC : 0 ≤ C) (hsmall : 2*C*R < 1)
    (hchord : ∀ p ∈ M, ∀ w ∈ M, ∀ a ∈ N p, |⟪a, w-p⟫_ℝ| ≤ C * ‖a‖ * ‖w-p‖^2) :
    let θ := serverDamping lam σ τ R d
    let c := s + θ • d
    let t := θ / σ
    let F := serverModel c lam t
    (∀ p ∈ M, IsMinOn F M p → Stationary N c lam t p) →
    ∃ x ∈ M, IsMinOn F M x ∧
      (∀ w ∈ M, (1-2*C*R)/(2*t)*‖w-x‖^2 ≤ F w - F x) ∧
      (∀ w ∈ M, F w ≤ F x → w = x) ∧
      (∀ w ∈ M, F w ≤ F s → Stationary N c lam t w → w = x) := by
  dsimp only
  intro hfermat
  let θ := serverDamping lam σ τ R d
  let c := s + θ • d
  let t := θ / σ
  let F := serverModel c lam t
  have hb := damping_radius s d lam σ τ R hl hσ hτ hR
  have ht : 0 < t := div_pos hb.1 hσ
  have hγ : 0 < (1-2*C*R)/(2*t) := div_pos (sub_pos.mpr hsmall) (by positivity)
  obtain ⟨x,hx,hm⟩ := hcompact.exists_isMinOn ⟨s,hs⟩ (continuous_server c lam t).continuousOn
  have hg := sublevel_stationary_growth M N s c x lam t C R hl ht hC hb.2
    (isMinOn_iff.mp hm s hs) (hfermat x hx hm) hx hchord
  refine ⟨x,hx,hm,hg,?_,?_⟩
  · intro w hw hwx
    exact ServerGrowth.unique_of_growth x w hγ (hg w hw) (sub_nonpos.mpr hwx)
  · intro w hw hlevel hstat
    have hg' := sublevel_stationary_growth M N s c w lam t C R hl ht hC hb.2 hlevel hstat hw hchord
    exact (ServerGrowth.unique_of_growth w x hγ (hg' x hx) (sub_nonpos.mpr (isMinOn_iff.mp hm w hw))).symm

#print axioms damping_radius
#print axioms sublevel_stationary_growth
#print axioms server_growth_of_geometry
end Convergence.ManifoldGrowthAudit
end
