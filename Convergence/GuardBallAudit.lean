import Convergence.PaperObjects

namespace Convergence.GuardBallAudit

open PaperObjects
open scoped InnerProductSpace
noncomputable section
variable {n : ℕ} {R : ℝ}

private theorem inside (u : V n) (hu : ‖u‖ ≤ R) : safeguard R u = u := by
  by_cases h : u = 0
  · simp [h, safeguard]
  · have hp := norm_pos_iff.mpr h
    have hratio : 1 ≤ R / ‖u‖ := (le_div_iff₀ hp).mpr (by simpa using hu)
    simp [safeguard, h, min_eq_left hratio]

private theorem outside (u : V n) (hR : 0 ≤ R) (hu : R < ‖u‖) :
    safeguard R u = (R / ‖u‖) • u := by
  have hp := hR.trans_lt hu
  simp [safeguard, norm_pos_iff.mp hp, min_eq_right ((div_le_one hp).mpr hu.le)]

private theorem scaled_gap (u : V n) (t : ℝ) : u - t • u = (1-t) • u := by
  rw [sub_smul, one_smul]

theorem clipping_bias (u : V n) (hR : 0 ≤ R) :
    ‖safeguard R u - u‖ = max (‖u‖-R) 0 := by
  by_cases hu : ‖u‖ ≤ R
  · simp [inside u hu, max_eq_right (sub_nonpos.mpr hu)]
  · have hlt := lt_of_not_ge hu
    have hp := hR.trans_lt hlt
    rw [norm_sub_rev, outside u hR hlt, scaled_gap, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr hlt.le)),
      max_eq_left (sub_nonneg.mpr hlt.le)]
    field_simp [hp.ne']

/-- The radial formula satisfies the projection variational inequality on the actual ball. -/
theorem clipping_variational (u v : V n) (hR : 0 ≤ R) (hv : ‖v‖ ≤ R) :
    ⟪u - safeguard R u, v - safeguard R u⟫_ℝ ≤ 0 := by
  by_cases hu : ‖u‖ ≤ R
  · simp [inside u hu]
  · have hlt := lt_of_not_ge hu
    have hp := hR.trans_lt hlt
    rw [outside u hR hlt, scaled_gap, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hp).mpr hlt.le))
    apply sub_nonpos.mpr
    calc
      _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hv hp.le
      _ = _ := by field_simp [hp.ne']; ring

theorem clipping_nonexpansive (u v : V n) (hR : 0 ≤ R) :
    ‖safeguard R u - safeguard R v‖ ≤ ‖u-v‖ := by
  let p := safeguard R u
  let q := safeguard R v
  have h₁ : 0 ≤ ⟪u-p, p-q⟫_ℝ := by
    have h := clipping_variational u q hR (safeguard_norm hR v)
    change ⟪u-p,q-p⟫_ℝ ≤ 0 at h
    rw [← neg_sub p q, inner_neg_right] at h
    exact neg_nonpos.mp h
  have h₂ := clipping_variational v p hR (safeguard_norm hR u)
  change ⟪v-q,p-q⟫_ℝ ≤ 0 at h₂
  have he : u-v = ((u-p)+(p-q))-(v-q) := by abel
  have hs : ‖p-q‖ ^ 2 ≤ ⟪u-v,p-q⟫_ℝ := by
    rw [he, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  have hh := hs.trans (real_inner_le_norm _ _)
  change ‖p-q‖ ≤ ‖u-v‖
  by_contra! hc
  nlinarith [mul_pos (sub_pos.mpr hc) ((norm_nonneg (u-v)).trans_lt hc)]

/-- Strict separation from every other feasible point proves uniqueness of the argmin. -/
theorem clipping_unique_projection (u : V n) (hR : 0 ≤ R) :
    IsNearest (Metric.closedBall 0 R) u (safeguard R u) ∧
      ∀ p, IsNearest (Metric.closedBall 0 R) u p → p = safeguard R u := by
  let p := safeguard R u
  have hp : p ∈ Metric.closedBall 0 R := by simpa [p] using safeguard_norm hR u
  have strong (v : V n) (hv : v ∈ Metric.closedBall 0 R) :
      ‖u-p‖^2 + ‖p-v‖^2 ≤ ‖u-v‖^2 := by
    have hvi := clipping_variational u v hR (by simpa using hv)
    change ⟪u-p,v-p⟫_ℝ ≤ 0 at hvi
    rw [← neg_sub p v, inner_neg_right] at hvi
    have he : u-v = (u-p)+(p-v) := by abel
    rw [he, norm_add_sq_real]
    linarith
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · intro v hv
    have h := strong v hv
    rw [norm_sub_rev p u, norm_sub_rev v u]
    nlinarith [norm_nonneg (u-v), norm_nonneg (u-p), sq_nonneg ‖p-v‖]
  · intro v h
    have hw := h.2 p hp
    rw [norm_sub_rev v u, norm_sub_rev p u] at hw
    by_contra! hne
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    nlinarith [strong v h.1, sq_pos_of_pos hn, sq_le_sq' (by linarith [norm_nonneg (u-v), norm_nonneg (u-p)] : -‖u-p‖ ≤ ‖u-v‖) hw]

theorem safeguarded_tube {M : Set (V n)} {w : V n} (u : V n) {r₀ : ℝ}
    (hR : 0 ≤ R) (hr : R < r₀) (hw : w ∈ M)
    (unique : ∀ c ∈ tube M r₀, ∃! x, IsNearest M c x) :
    ∃! x, IsNearest M (w + safeguard R u) x := by
  apply unique
  apply Metric.mem_cthickening_of_dist_le _ w _ _ hw
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (safeguard_norm hR u).trans hr.le

/-- The three radial estimates, tangent preservation, and nearest-point existence and
uniqueness under the radius property used in the manuscript. -/
theorem clipping_properties (u v : V n) (hR : 0 ≤ R) :
    ‖safeguard R u‖ ≤ R ∧ ‖safeguard R u - safeguard R v‖ ≤ ‖u-v‖ ∧
    ‖safeguard R u - u‖ = max (‖u‖-R) 0 ∧
    (∀ T : Submodule ℝ (V n), u ∈ T → safeguard R u ∈ T) ∧
    (∀ (M : Set (V n)) (w : V n) (r₀ : ℝ), R < r₀ → w ∈ M →
      (∀ c ∈ tube M r₀, ∃! x, IsNearest M c x) → ∃! x, IsNearest M (w + safeguard R u) x) :=
  ⟨safeguard_norm hR u, clipping_nonexpansive u v hR, clipping_bias u hR,
    fun T => safeguard_tangent T R, fun _ _ _ => safeguarded_tube u hR⟩

#print axioms clipping_properties
#print axioms clipping_bias
#print axioms clipping_variational
#print axioms clipping_nonexpansive
#print axioms clipping_unique_projection
#print axioms safeguarded_tube

end
end Convergence.GuardBallAudit

