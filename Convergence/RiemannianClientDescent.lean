import Convergence.EndpointGeometry
import Convergence.MoreauBounds
import Convergence.Certificates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The client takes a full tangent step `d`. Its actual chord is `d + h`.
The geometric inputs are the normal-chord and quadratic projection-remainder estimates.
All inner products use the induced metric. The batch error is pathwise. -/

noncomputable section
open scoped InnerProductSpace
open Convergence.EndpointGeometry (project project_add_complement project_pythagoras)

namespace Convergence.RiemannianClientDescent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem project_norm_le (T : Submodule ℝ V) [T.HasOrthogonalProjection] (g : V) :
    ‖project T g‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [project_pythagoras T g, sq_nonneg ‖project Tᗮ g‖]

private theorem normal_norm_le (T : Submodule ℝ V) [T.HasOrthogonalProjection] (g : V) :
    ‖project Tᗮ g‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [project_pythagoras T g, sq_nonneg ‖project T g‖]

private theorem inner_project_of_mem (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (g : V) {d : V} (hd : d ∈ T) : ⟪project T g, d⟫_ℝ = ⟪g, d⟫_ℝ := by
  conv_rhs => rw [← project_add_complement T g, inner_add_left]
  have hn : project Tᗮ g ∈ Tᗮ := (Tᗮ.orthogonalProjection g).property
  rw [Submodule.inner_left_of_mem_orthogonal hd hn, add_zero]

/-- A self-adjoint metric bounded in quadratic-form order has the same
operator-norm bound, including the singular and zero cases. -/
theorem norm_le_of_spectral_cap (Q : V →L[ℝ] V) {cap : ℝ} (hc : 0 ≤ cap)
    (hsym : ∀ x y : V, ⟪Q x,y⟫_ℝ = ⟪x,Q y⟫_ℝ)
    (hQ : ∀ x : V, 0 ≤ ⟪Q x,x⟫_ℝ ∧ ⟪Q x,x⟫_ℝ ≤ cap * ‖x‖^2) :
    ‖Q‖ ≤ cap := by
  apply Q.opNorm_le_bound hc
  intro x
  have hsym' : ⟪Q (Q x),x⟫_ℝ = ‖Q x‖^2 := by
    rw [hsym, real_inner_self_eq_norm_sq]
  by_cases hzero : cap = 0
  · subst cap
    have hz (v : V) : ⟪Q v,v⟫_ℝ = 0 := le_antisymm (by simpa using (hQ v).2) (hQ v).1
    have he := hz (x + Q x)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hz x, hz (Q x),
      hsym', real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (Q x)]
  · have hpos := lt_of_le_of_ne hc (Ne.symm hzero)
    have hp := (hQ (cap • x - Q x)).1
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hsym'] at hp
    have h₁ : cap * ‖Q x‖^2 ≤ cap * (cap * ⟪Q x,x⟫_ℝ) := by
      nlinarith only [hp, (hQ (Q x)).2]
    have h₂ := (le_of_mul_le_mul_left h₁ hpos).trans
      (mul_le_mul_of_nonneg_left (hQ x).2 hc)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp
    nlinarith only [h₂]

/-- The nearest-point property gives the comparison with the old feasible point.
    Its normal optimality condition, tangent-projector variation and the normal-chord
    bound then give the actual projection defect used below. -/
theorem nearest_point_step_remainder (T U : Submodule ℝ V)
    [T.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (S : Set V) {y z d : V} {CN LT : ℝ} (hCN : 0 ≤ CN) (hLT : 0 ≤ LT)
    (hd : d ∈ T) (hy : y ∈ S) (hnearest : ∀ v ∈ S, ‖y+d-z‖ ≤ ‖y+d-v‖)
    (hnormal : project U (y+d-z) = 0)
    (hchord : ‖(z-y) - project T (z-y)‖ ≤ CN * ‖z-y‖^2)
    (hvar : ‖project T-project U‖ ≤ LT*‖z-y‖) :
    ‖z-y-d‖ ≤ (4*CN+2*LT)*‖d‖^2 := by
  have hcompare : ‖y+d-z‖ ≤ ‖d‖ := by simpa using hnearest y hy
  have hId : project T d = d := Submodule.orthogonalProjection_eq_self_iff.mpr hd
  simpa only [hId] using
    Convergence.Certificates.projection_remainder (project T) (project U) d (z-y)
      (y+d-z) CN LT hCN hLT (by abel) hcompare hnormal hchord hvar

/-- Integrating the one-sided derivative comparison on the chord gives the factor
    one half in the ambient descent lemma. Only the segment between the points is used. -/
theorem ambient_chord_upper [CompleteSpace V] (f : V → ℝ) (G : V → V) (y p : V) (L : ℝ)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGradientAt f (G (y + t • p)) (y + t • p))
    (hLip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G (y + t • p) - G y‖ ≤ L * ‖t • p‖) :
    f (y+p) - f y ≤ ⟪G y, p⟫_ℝ + L/2 * ‖p‖^2 := by
  let gap := fun t : ℝ => f (y + t • p) - t*⟪G y, p⟫_ℝ - t^2*(L/2*‖p‖^2)
  let slope := fun t : ℝ => ⟪G (y + t • p), p⟫_ℝ - ⟪G y, p⟫_ℝ - t*L*‖p‖^2
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt gap (slope t) t := by
    have hpath : HasDerivAt (fun t : ℝ => y + t • p) p t := by
      simpa using (hasDerivAt_const t y).add ((hasDerivAt_id' t).smul_const p)
    have houter : HasFDerivAt f (InnerProductSpace.toDual ℝ V (G (y+t•p)))
        ((fun r : ℝ => y+r•p) t) := (hgrad t ht).hasFDerivAt
    have hf : HasDerivAt (fun t : ℝ => f (y+t•p)) ⟪G (y+t•p), p⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply] using
        houter.comp_hasDerivAt t hpath
    have hder := (hf.sub ((hasDerivAt_id' t).mul_const ⟪G y,p⟫_ℝ)).sub
      ((hasDerivAt_pow 2 t).mul_const (L/2*‖p‖^2))
    convert hder using 1
    simp [gap, slope]
    ring
  have hanti : AntitoneOn gap (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have haux := mul_le_mul_of_nonneg_right (hLip t ht') (norm_nonneg p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1] at haux
    have hinner := real_inner_le_norm (G (y+t•p)-G y) p
    rw [inner_sub_left] at hinner
    dsimp [slope]
    linarith
  have h := hanti (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) zero_le_one
  simp [gap] at h
  linarith

/-- Deng--Hu's restricted Taylor bound with the base point's normal gradient.
    The ambient descent lemma and the normal-chord estimate are supplied separately. -/
theorem riemannian_chord_upper (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (f : V → ℝ) (y p g : V) (L C : ℝ)
    (hTaylor : f (y + p) - f y ≤ ⟪g, p⟫_ℝ + L / 2 * ‖p‖ ^ 2)
    (hChord : ∀ n ∈ Tᗮ, |⟪n, p⟫_ℝ| ≤ C * ‖n‖ * ‖p‖ ^ 2) :
    f (y + p) - f y ≤ ⟪project T g, p⟫_ℝ + (L / 2 + C * ‖project Tᗮ g‖) * ‖p‖ ^ 2 := by
  have hmem : project Tᗮ g ∈ Tᗮ := (Tᗮ.orthogonalProjection g).property
  have hn := (abs_le.mp (hChord _ hmem)).2
  have hdecomp := congrArg (fun v : V => ⟪v, p⟫_ℝ) (project_add_complement T g)
  simp only [inner_add_left] at hdecomp
  linarith

/-- Comparing the two Riemannian gradients in the same ambient space uses the
    variation of the tangent projector rather than the normal-chord constant. -/
theorem projected_gradient_lipschitz (T U : Submodule ℝ V)
    [T.HasOrthogonalProjection] [U.HasOrthogonalProjection] (g g' p : V) (L LT M : ℝ)
    (hL : ‖g - g'‖ ≤ L * ‖p‖) (ht : ‖project T - project U‖ ≤ LT * ‖p‖)
    (hM : ‖g'‖ ≤ M) (hLT : 0 ≤ LT) :
    ‖project T g - project U g'‖ ≤ (L + LT * M) * ‖p‖ := by
  have hid : project T g - project U g' =
      project T (g - g') + (project T - project U) g' := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [hid]
  calc
    _ ≤ ‖project T (g - g')‖ + ‖(project T - project U) g'‖ := norm_add_le _ _
    _ ≤ L * ‖p‖ + (LT * ‖p‖) * M :=
      add_le_add ((project_norm_le T _).trans hL)
        (((project T - project U).le_opNorm g').trans
          (mul_le_mul ht hM (norm_nonneg _) (mul_nonneg hLT (norm_nonneg _))))
    _ = _ := by ring

/-- `τ` is the ratio of the client envelope weight to the envelope width. -/
def metric (σ τ ρ : ℝ) (Q : V →L[ℝ] V) : V →L[ℝ] V :=
  (σ + τ) • ContinuousLinearMap.id ℝ V + ρ • Q

private theorem metric_work (σ τ ρ : ℝ) (Q : V →L[ℝ] V) (d : V) :
    ⟪metric σ τ ρ Q d, d⟫_ℝ = (σ + τ) * ‖d‖ ^ 2 + ρ * ⟪Q d, d⟫_ℝ := by
  simp [metric, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- The tangent KKT equation determines exactly how much work the true
    Riemannian gradient does in the computed direction. -/
theorem riemannian_tangent_work (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (g e d : V) (σ τ ρ : ℝ) (Q : V →L[ℝ] V) (hd : d ∈ T)
    (hkkt : ∀ v ∈ T, ⟪g + e + metric σ τ ρ Q d, v⟫_ℝ = 0) :
    ⟪project T g, d⟫_ℝ =
      -(σ + τ) * ‖d‖ ^ 2 - ρ * ⟪Q d, d⟫_ℝ - ⟪project T e, d⟫_ℝ := by
  rw [inner_project_of_mem T g hd, inner_project_of_mem T e hd]
  have h := hkkt d hd
  simp only [inner_add_left, metric_work] at h
  linarith

/-- Unreduced curvature and projection-error terms for any client's penalty and metric. -/
theorem client_change_with_remainder (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (f : V → ℝ) (y g e d h : V) (Q : V →L[ℝ] V) (σ τ ρ CN L : ℝ) (hd : d ∈ T)
    (hChord : ∀ n ∈ Tᗮ, |⟪n,d+h⟫_ℝ| ≤ CN*‖n‖*‖d+h‖^2)
    (hTaylor : f (y+(d+h)) - f y ≤ ⟪g,d+h⟫_ℝ + (σ+L)/2*‖d+h‖^2)
    (hkkt : ∀ v ∈ T, ⟪g+e+metric σ τ ρ Q d, v⟫_ℝ = 0) :
    f (y+(d+h)) - f y ≤ -⟪metric σ τ ρ Q d,d⟫_ℝ - ⟪project T e,d⟫_ℝ
      + ‖project T g‖*‖h‖ + ((σ+L)/2 + CN*‖project Tᗮ g‖)*‖d+h‖^2 := by
  have hriem := riemannian_chord_upper T f y (d+h) g (σ+L) CN hTaylor hChord
  rw [inner_add_right, riemannian_tangent_work T g e d σ τ ρ Q hd hkkt] at hriem
  rw [metric_work]
  linarith [real_inner_le_norm (project T g) h]

omit [InnerProductSpace ℝ V] in
private theorem projected_step_bounds (d h : V) {a C : ℝ}
    (hC : 0 ≤ C) (hd : ‖d‖ ≤ a) (hCsmall : C * a ≤ 1 / 32)
    (hrem : ‖h‖ ≤ C * ‖d‖ ^ 2) :
    a * ‖h‖ ≤ ‖d‖ ^ 2 / 32 ∧ ‖h‖ ≤ ‖d‖ / 32 ∧ ‖d + h‖ ≤ 33 / 32 * ‖d‖ := by
  have ha := (norm_nonneg d).trans hd
  have hrad := mul_le_mul_of_nonneg_left hrem ha
  have hcurv := mul_le_mul_of_nonneg_right hCsmall (sq_nonneg ‖d‖)
  have hsmall := (mul_le_mul_of_nonneg_left hd hC).trans hCsmall
  have hl := mul_le_mul_of_nonneg_right hsmall (norm_nonneg d)
  have hh : ‖h‖ ≤ ‖d‖ / 32 := by nlinarith
  exact ⟨by nlinarith, hh, by linarith [norm_add_le d h]⟩

/-- The signed one-step estimate at the actual projected point. The hypotheses
    on `a`, `C`, the normal-chord constant and `L` are the paper's parameter
    bounds after its multiplier induction. `e` can be an arbitrary batch error. -/
theorem projected_client_signed (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (f : V → ℝ) (y g e d h : V) (Q : V →L[ℝ] V) {σ τ ρ a C CN L : ℝ}
    (hσ : 0 < σ) (hC : 0 ≤ C) (hCN : 0 ≤ CN)
    (hd : d ∈ T) (hr : ‖d‖ ≤ a) (hg : ‖g‖ ≤ a * σ)
    (hCsmall : C * a ≤ 1 / 32) (hNsmall : CN * a ≤ 1 / 128) (hLsmall : L ≤ σ / 128)
    (hrem : ‖h‖ ≤ C * ‖d‖ ^ 2)
    (hChord : ∀ n ∈ Tᗮ, |⟪n, d+h⟫_ℝ| ≤ CN * ‖n‖ * ‖d+h‖ ^ 2)
    (hTaylor : f (y + (d + h)) - f y ≤ ⟪g, d+h⟫_ℝ + (σ + L) / 2 * ‖d+h‖ ^ 2)
    (hkkt : ∀ v ∈ T, ⟪g + e + metric σ τ ρ Q d, v⟫_ℝ = 0) :
    f (y + (d + h)) - f y ≤ -(5 * σ / 12 + τ) * ‖d‖ ^ 2 -
      ρ * ⟪Q d, d⟫_ℝ - ⟪project T e, d⟫_ℝ := by
  obtain ⟨hah, _, hp⟩ := projected_step_bounds d h hC hr hCsmall hrem
  have hriem := riemannian_chord_upper T f y (d+h) g (σ+L) CN hTaylor hChord
  rw [inner_add_right, riemannian_tangent_work T g e d σ τ ρ Q hd hkkt] at hriem
  have herr : ⟪project T g, h⟫_ℝ ≤ σ / 32 * ‖d‖ ^ 2 := by
    have hb := mul_le_mul_of_nonneg_right ((project_norm_le T g).trans hg) (norm_nonneg h)
    nlinarith [real_inner_le_norm (project T g) h, mul_le_mul_of_nonneg_left hah hσ.le]
  have hcurv : (σ+L)/2 + CN * ‖project Tᗮ g‖ ≤ (1/2 + 1/256 + 1/128) * σ := by
    have hg' := (normal_norm_le T g).trans hg
    nlinarith [mul_le_mul_of_nonneg_left hg' hCN,
      mul_le_mul_of_nonneg_right hNsmall hσ.le]
  have hp2 := mul_self_le_mul_self (norm_nonneg (d+h)) hp
  have hterm : ((σ+L)/2 + CN * ‖project Tᗮ g‖) * ‖d+h‖^2 ≤
      ((1/2 + 1/256 + 1/128) * σ) * ((33/32)^2 * ‖d‖^2) := by
    apply mul_le_mul hcurv _ (sq_nonneg _) (by positivity)
    nlinarith
  nlinarith [mul_nonneg hσ.le (sq_nonneg ‖d‖)]

/-- Young's inequality charges the tangent batch error to the current penalty.
    This converts the signed estimate to the true-block inequality summed over the local loop. -/
theorem client_batch_charge (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (d e : V) {Δ σ τ metricGain b : ℝ} (hσ : 0 < σ) (he : ‖project T e‖ ≤ b)
    (hsigned : Δ ≤ -(5*σ/12 + τ)*‖d‖^2 - metricGain - ⟪project T e, d⟫_ℝ) :
    Δ ≤ -(7*σ/24 + τ)*‖d‖^2 - metricGain + 2*b^2/σ := by
  have he' := (abs_le.mp (abs_real_inner_le_norm (project T e) d)).1
  have hwork := mul_le_mul_of_nonneg_right he (norm_nonneg d)
  have hy : b * ‖d‖ ≤ σ/8 * ‖d‖^2 + 2*b^2/σ := by
    rw [add_comm (σ/8*‖d‖^2), ← sub_le_iff_le_add, le_div_iff₀ hσ]
    nlinarith [sq_nonneg (σ*‖d‖-4*b)]
  linarith

/-- One finite-sum client step from chordwise gradient smoothness and the
    subproblem's tangent first-order condition, including the charge for its actual batch. -/
theorem projected_client_pathwise [CompleteSpace V]
    (T : Submodule ℝ V) [T.HasOrthogonalProjection]
    (f : V → ℝ) (G : V → V) (y e d h : V) (Q : V →L[ℝ] V) {σ τ ρ a C CN L b : ℝ}
    (hσ : 0 < σ) (hC : 0 ≤ C) (hCN : 0 ≤ CN)
    (hd : d ∈ T) (hr : ‖d‖ ≤ a) (hg : ‖G y‖ ≤ a*σ) (he : ‖project T e‖ ≤ b)
    (hCsmall : C*a ≤ 1/32) (hNsmall : CN*a ≤ 1/128) (hLsmall : L ≤ σ/128)
    (hrem : ‖h‖ ≤ C*‖d‖^2)
    (hChord : ∀ n ∈ Tᗮ, |⟪n, d+h⟫_ℝ| ≤ CN*‖n‖*‖d+h‖^2)
    (hgrad : ∀ t ∈ Set.Icc (0:ℝ) 1,
      HasGradientAt f (G (y+t•(d+h))) (y+t•(d+h)))
    (hLip : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖G (y+t•(d+h))-G y‖ ≤ (σ+L)*‖t•(d+h)‖)
    (hkkt : ∀ v ∈ T, ⟪G y+e+metric σ τ ρ Q d, v⟫_ℝ = 0) :
    f (y+(d+h)) - f y ≤ -(7*σ/24+τ)*‖d‖^2 - ρ*⟪Q d,d⟫_ℝ + 2*b^2/σ := by
  have hTaylor := ambient_chord_upper f G y (d+h) (σ+L) hgrad hLip
  exact client_batch_charge T d e hσ he
    (projected_client_signed T f y (G y) e d h Q hσ hC hCN hd hr hg
      hCsmall hNsmall hLsmall hrem hChord hTaylor hkkt)

/-- Sum the true-block gain with the same penalty across the local steps of a single round. -/
theorem client_epoch_descent (E : ℕ) (value gain : ℕ → ℝ) (σ b : ℝ)
    (hstep : ∀ k < E, value (k+1) - value k ≤ -gain k + 2*b^2/σ) :
    value E - value 0 ≤ -(∑ k ∈ Finset.range E, gain k) + E*(2*b^2/σ) := by
  have hs := Finset.sum_le_sum (s := Finset.range E)
    (fun k hk => hstep k (Finset.mem_range.mp hk))
  rw [Finset.sum_range_sub] at hs
  simpa only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] using hs

/-- Sampled anchored surrogate at one fixed batch, with `r` the smooth envelope. -/
def sampledBlock (r : V → ℝ) (g π y s : V) (σ γ ρ : ℝ) (Q : V →L[ℝ] V)
    (z : V) : ℝ :=
  ⟪g, z-y⟫_ℝ + γ*r z + ⟪π, z-s⟫_ℝ + σ/2*‖z-s‖^2 + ρ/2*⟪Q (z-y), z-y⟫_ℝ

/-- Expanding the actual sampled surrogate reduces its upper bound to the
    Moreau envelope Taylor bound. No estimate of the size of the step is used here. -/
theorem sampled_block_majorant (r : V → ℝ) (g π y s v p : V)
    (σ γ η ρ : ℝ) (Q : V →L[ℝ] V) (hγ : 0 ≤ γ)
    (henv : r (y+p)-r y ≤ ⟪v, p⟫_ℝ + η⁻¹/2*‖p‖^2) :
    sampledBlock r g π y s σ γ ρ Q (y+p) - sampledBlock r g π y s σ γ ρ Q y ≤
      ⟪g + π + σ • (y-s) + γ • v, p⟫_ℝ + ⟪metric σ (γ/η) ρ Q p, p⟫_ℝ/2 := by
  have hshift : y + p - s = (y-s) + p := by abel
  simp only [sampledBlock, add_sub_cancel_left, sub_self, map_zero, inner_zero_left,
    inner_zero_right, hshift, inner_add_left, inner_add_right, norm_add_sq_real,
    real_inner_smul_left, metric_work, div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left henv hγ]

/-- The quadratic majorant is evaluated at the displacement of the actual point.
    The tangent KKT equation removes its mixed linear term up to the projection defect. -/
theorem projected_sampled_descent (T : Submodule ℝ V) (ψ : V → ℝ)
    (y a d h : V) (Q : V →L[ℝ] V) {σ τ ρ rad C : ℝ}
    (hσ : 0 < σ) (hC : 0 ≤ C) (hd : d ∈ T) (hr : ‖d‖ ≤ rad)
    (ha : ‖a‖ ≤ rad*σ) (hCsmall : C*rad ≤ 1/32) (hrem : ‖h‖ ≤ C*‖d‖^2)
    (hmetric : ‖metric σ τ ρ Q - σ • ContinuousLinearMap.id ℝ V‖ ≤ σ/8)
    (hsym : ∀ u v : V, ⟪metric σ τ ρ Q u, v⟫_ℝ = ⟪u, metric σ τ ρ Q v⟫_ℝ)
    (hkkt : ∀ v ∈ T, ⟪a + metric σ τ ρ Q d, v⟫_ℝ = 0)
    (hmodel : ψ (y+(d+h)) - ψ y ≤
      ⟪a, d+h⟫_ℝ + ⟪metric σ τ ρ Q (d+h), d+h⟫_ℝ/2) :
    ψ (y+(d+h)) - ψ y ≤ -(11*σ/24 + τ/2)*‖d‖^2 - ρ/2*⟪Q d, d⟫_ℝ := by
  let B := metric σ τ ρ Q
  have hk : ⟪a+B d, d⟫_ℝ = 0 := hkkt d hd
  have hm (u : V) : ‖B u - σ • u‖ ≤ σ/8 * ‖u‖ := by
    calc
      _ = ‖(B - σ • ContinuousLinearMap.id ℝ V) u‖ := rfl
      _ ≤ ‖B - σ • ContinuousLinearMap.id ℝ V‖ * ‖u‖ :=
        (B - σ • ContinuousLinearMap.id ℝ V).le_opNorm u
      _ ≤ _ := mul_le_mul_of_nonneg_right hmetric (norm_nonneg _)
  have hBn (u : V) : ‖B u‖ ≤ (9*σ/8)*‖u‖ := by
    have ht := norm_add_le (B u - σ • u) (σ • u)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at ht
    linarith [hm u]
  have hres : ‖a+B d‖ ≤ (9/8)*rad*σ := by
    have hp : ‖a+B d‖ ≤ ‖(a+B d)-σ • d‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real, real_inner_smul_right, hk]
      nlinarith [sq_nonneg ‖σ • d‖]
    rw [add_sub_assoc] at hp
    nlinarith [norm_add_le a (B d-σ • d), hm d,
      mul_le_mul_of_nonneg_left hr (show 0 ≤ σ/8 by positivity)]
  obtain ⟨hrh, hh, _⟩ := projected_step_bounds d h hC hr hCsmall hrem
  have he1 : ⟪a+B d, h⟫_ℝ ≤ 9*σ/(8*32) * ‖d‖^2 := by
    have ha' := mul_le_mul_of_nonneg_right hres (norm_nonneg h)
    nlinarith [real_inner_le_norm (a + B d) h, mul_le_mul_of_nonneg_left hrh hσ.le]
  have he2 : ⟪B h, h⟫_ℝ ≤ 9*σ/(8*32^2) * ‖d‖^2 := by
    have hh2 := mul_self_le_mul_self (norm_nonneg h) hh
    have hb' := mul_le_mul_of_nonneg_right (hBn h) (norm_nonneg h)
    nlinarith [real_inner_le_norm (B h) h, mul_le_mul_of_nonneg_left hh2 hσ.le]
  change ψ _ - ψ _ ≤ ⟪a, d+h⟫_ℝ + ⟪B (d+h), d+h⟫_ℝ/2 at hmodel
  have hcross : ⟪B h, d⟫_ℝ = ⟪B d, h⟫_ℝ := (hsym h d).trans (real_inner_comm _ _)
  rw [map_add, inner_add_right, inner_add_right, inner_add_left, inner_add_left,
    hcross] at hmodel
  rw [inner_add_left] at hk he1
  have hBd : ⟪B d, d⟫_ℝ = (σ+τ)*‖d‖^2 + ρ*⟪Q d, d⟫_ℝ := metric_work ..
  nlinarith [mul_nonneg hσ.le (sq_nonneg ‖d‖)]

/-- A nonzero full step strictly decreases the sampled subproblem. A singular
    preconditioner is allowed, since the penalty provides strict curvature. -/
theorem sampled_strict_of_nonzero (d : V) (Q : V →L[ℝ] V) {σ τ ρ old new : ℝ}
    (hd : d ≠ 0) (hσ : 0 < σ) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hQ : 0 ≤ ⟪Q d,d⟫_ℝ)
    (h : new-old ≤ -(11*σ/24 + τ/2)*‖d‖^2 - ρ/2*⟪Q d,d⟫_ℝ) : new < old := by
  have hcoef : 0 < 11*σ/24 + τ/2 := by linarith
  have hwork := mul_pos hcoef (sq_pos_of_pos (norm_pos_iff.mpr hd))
  linarith [mul_nonneg hρ hQ]

end Convergence.RiemannianClientDescent
