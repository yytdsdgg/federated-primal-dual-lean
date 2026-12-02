import Convergence.PenaltyGrowth
import Convergence.EndpointGeometry

/-! Energy and tube bounds for the auxiliary client multiplier.
The flat step index is the round index times the number of local steps plus
the local index. The projection remainder estimate is required only on the
radius on which the geometric lemma supplies it. -/

namespace Convergence.ClientPenaltyInvariant

open scoped InnerProductSpace BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Test the tangent equation with the actual minimizer and separate
the positive semidefinite part of its metric. -/
theorem tested_metric (T : Submodule ℝ V) (p g d : V) (Q : V →L[ℝ] V)
    {σ τ ρ : ℝ} (hd : d ∈ T) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) (hQ : 0 ≤ ⟪Q d, d⟫_ℝ)
    (hkkt : ∀ v ∈ T, ⟪p + g + (σ + τ) • d + ρ • Q d, v⟫_ℝ = 0) :
    0 ≤ τ * ‖d‖ ^ 2 + ρ * ⟪Q d, d⟫_ℝ ∧
    ⟪p + g, d⟫_ℝ + σ * ‖d‖ ^ 2 + (τ * ‖d‖ ^ 2 + ρ * ⟪Q d, d⟫_ℝ) = 0 := by
  refine ⟨add_nonneg (mul_nonneg hτ (sq_nonneg _)) (mul_nonneg hρ hQ), ?_⟩
  have ht := hkkt d hd
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at ht ⊢
  linarith only [ht]

/-- Cauchy--Schwarz applied to the tested equation gives both the
multiplier work and the step bound, even when the step vanishes. -/
theorem tangent_work_bound (p g d : V) {σ M excess : ℝ}
    (hg : ‖g‖ ≤ M) (hexcess : 0 ≤ excess)
    (htest : ⟪p + g, d⟫_ℝ + σ * ‖d‖ ^ 2 + excess = 0) :
    ⟪p, d⟫_ℝ ≤ -σ * ‖d‖ ^ 2 + M * ‖d‖ ∧ σ * ‖d‖ ≤ ‖p‖ + M := by
  rw [inner_add_left] at htest
  have hgd := (abs_le.mp (abs_real_inner_le_norm g d)).1
  have hpd := (abs_le.mp (abs_real_inner_le_norm p d)).1
  have hwork : ⟪p, d⟫_ℝ ≤ -σ * ‖d‖ ^ 2 + M * ‖d‖ := by
    nlinarith only [htest, hgd, hexcess, mul_le_mul_of_nonneg_right hg (norm_nonneg d)]
  refine ⟨hwork, ?_⟩
  by_cases hzero : d = 0
  · have hM := (norm_nonneg g).trans hg
    simp [hzero, add_nonneg (norm_nonneg p) hM]
  · have hpos := norm_pos_iff.mpr hzero
    exact le_of_mul_le_mul_right (by nlinarith only [hwork, hpd] :
      σ * ‖d‖ * ‖d‖ ≤ (‖p‖ + M) * ‖d‖) hpos

/-- The negative term retained here also controls the energy of the first
local loop after summation. -/
theorem multiplier_increment (p d h : V) {σ M a C : ℝ}
    (hσ : 0 < σ) (hM : 0 ≤ M) (hC : 0 ≤ C) (hsmall : C * a ≤ 1 / 32)
    (hp : ‖p‖ + M ≤ a * σ) (hd : ‖d‖ ≤ a)
    (hwork : ⟪p, d⟫_ℝ ≤ -σ * ‖d‖ ^ 2 + M * ‖d‖)
    (hrem : ‖h‖ ≤ C * ‖d‖ ^ 2) :
    ‖p + σ • (d + h)‖ ^ 2 - ‖p‖ ^ 2 ≤ -(σ * ‖d‖) ^ 2 / 4 + (5 / 3 : ℝ) * M ^ 2 := by
  have hCa := (mul_le_mul_of_nonneg_left hd hC).trans hsmall
  have hnorm : ‖d + h‖ ≤ (33 / 32 : ℝ) * ‖d‖ := by
    nlinarith only [norm_add_le d h, hrem, mul_le_mul_of_nonneg_right hCa (norm_nonneg d)]
  have hnormsq := mul_self_le_mul_self (norm_nonneg (d + h)) hnorm
  have hcross : ⟪p, h⟫_ℝ ≤ (1 / 32 : ℝ) * (σ * ‖d‖ ^ 2) := by
    calc
      _ ≤ ‖p‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ (a * σ) * (C * ‖d‖ ^ 2) :=
        mul_le_mul (by linarith only [hp, hM]) hrem (norm_nonneg _) (by linarith [norm_nonneg p])
      _ = (C * a) * (σ * ‖d‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  rw [norm_add_sq_real, real_inner_smul_right, inner_add_right, norm_smul,
    Real.norm_of_nonneg hσ.le]
  nlinarith only [mul_le_mul_of_nonneg_left hwork hσ.le,
    mul_le_mul_of_nonneg_left hcross hσ.le,
    mul_le_mul_of_nonneg_left hnormsq (sq_nonneg σ),
    sq_nonneg (3 * σ * ‖d‖ - 5 * M), sq_nonneg (σ * ‖d‖)]

/-- The initial penalty and its growth share one radius budget. -/
theorem joint_radius_bound {p M E j σ σ₀ δ a : ℝ}
    (hσ : 0 < σ) (hs : 0 < σ₀) (hd : 0 < δ) (hj : 0 < j) (ha : 0 < a)
    (hp : p ^ 2 ≤ (5 / 3 : ℝ) * M ^ 2 * (E * j))
    (hg : σ₀ ^ 2 + 2 * δ * j ≤ σ ^ 2)
    (hc : M ^ 2 / σ₀ ^ 2 + (5 / 6 : ℝ) * E * M ^ 2 / δ ≤ a ^ 2) :
    p + M ≤ a * σ := by
  classical
  let b := 2 * δ * j
  have hb : 0 < b := by dsimp [b]; positivity
  have hs2 := sq_pos_of_pos hs
  have hvar : p ^ 2 / b ≤ (5 / 6 : ℝ) * E * M ^ 2 / δ := by
    apply (div_le_iff₀ hb).mpr
    dsimp [b]
    convert hp using 1
    field_simp
    ring
  have hcs : (p + M) ^ 2 ≤ (σ₀ ^ 2 + b) * (M ^ 2 / σ₀ ^ 2 + p ^ 2 / b) := by
    rw [show (σ₀ ^ 2 + b) * (M ^ 2 / σ₀ ^ 2 + p ^ 2 / b) =
          ((σ₀ ^ 2 + b) * (M ^ 2 * b + p ^ 2 * σ₀ ^ 2)) / (σ₀ ^ 2 * b) by
          field_simp [ne_of_gt hs, ne_of_gt hb]]
    apply (le_div_iff₀ (mul_pos hs2 hb)).mpr
    nlinarith only [sq_nonneg (p * σ₀ ^ 2 - M * b)]
  have hc' := (add_le_add_left hvar (M ^ 2 / σ₀ ^ 2)).trans hc
  have hsq : (p + M) ^ 2 ≤ (a * σ) ^ 2 := calc
    _ ≤ _ := hcs
    _ ≤ (σ₀ ^ 2 + b) * a ^ 2 := mul_le_mul_of_nonneg_left hc' (by positivity)
    _ ≤ σ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    _ = _ := by ring
  by_contra! hn
  have hlt := mul_self_lt_mul_self (mul_nonneg ha.le hσ.le) hn
  nlinarith only [hlt, hsq]

/-- A growth parameter explicit in the number of local steps suffices even
when the initial divisor attains the lower endpoint three quarters. -/
theorem joint_public_calibration {M E σ₀ δ a : ℝ}
    (hd : 0 < δ) (hstart : 3 * δ ≤ σ₀ ^ 2)
    (hbudget : (5 * E / 6 + 1 / 3) * M ^ 2 ≤ δ * a ^ 2) :
    M ^ 2 / σ₀ ^ 2 + (5 / 6 : ℝ) * E * M ^ 2 / δ ≤ a ^ 2 := by
  have hm := div_le_div_of_nonneg_left (sq_nonneg M) (by positivity : 0 < 3 * δ) hstart
  apply (add_le_add_right hm _).trans
  rw [show M ^ 2 / (3 * δ) + (5 / 6 : ℝ) * E * M ^ 2 / δ = ((5 * E / 6 + 1 / 3) * M ^ 2) / δ by
    field_simp [ne_of_gt hd]
    ring]
  exact (div_le_iff₀ hd).mpr (by simpa [mul_comm] using hbudget)

/-- The common penalty used by the local step numbered t. At each round
boundary the next trajectory entry is the preceding terminal multiplier. -/
def stepPenalty (σ : ℕ → ℝ) (E t : ℕ) : ℝ := σ (t / E + 1)

/-- Bootstrap for the full projected steps, from a bounded sampled force and
the tangent optimality equation. The projection remainder is conditional on
the current step lying in the tube; the conclusion supplies that condition
at every step. -/
theorem trajectory_invariant (σ : ℕ → ℝ) (p d h g : ℕ → V) (extra : ℕ → ℝ)
    {E : ℕ} (hE : 0 < E) {δ M a C : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (ha : 0 < a) (hC : 0 ≤ C) (hCa : C * a ≤ 1 / 32)
    (hzero : 0 < σ 0) (hrec : ∀ j, σ (j+1) = σ j + δ / σ j)
    (hinit : M ^ 2 / σ 0 ^ 2 + (5 / 6 : ℝ) * (E : ℝ) * M ^ 2 / δ ≤ a ^ 2)
    (hp0 : p 0 = 0) (hg : ∀ t, ‖g t‖ ≤ M) (hextra : ∀ t, 0 ≤ extra t)
    (hkkt : ∀ t, ⟪p t + g t, d t⟫_ℝ + stepPenalty σ E t * ‖d t‖ ^ 2 + extra t = 0)
    (hupdate : ∀ t, p (t+1) = p t + stepPenalty σ E t • (d t + h t))
    (hh : ∀ t, ‖d t‖ ≤ a → ‖h t‖ ≤ C * ‖d t‖ ^ 2) (n : ℕ) :
    ‖p n‖ ^ 2 ≤ (5 / 3 : ℝ) * M ^ 2 * n ∧
      (‖p n‖ + M) / stepPenalty σ E n ≤ a ∧ ‖d n‖ ≤ a := by
  have hmono (j : ℕ) : σ 0 ≤ σ j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [hrec]
      exact ih.trans (le_add_of_nonneg_right (div_pos hδ (hzero.trans_le ih)).le)
  have hpos (t : ℕ) : 0 < stepPenalty σ E t := hzero.trans_le (hmono _)
  have hrad (t : ℕ) (hp : ‖p t‖ ^ 2 ≤ (5 / 3 : ℝ) * M ^ 2 * t) :
      ‖p t‖ + M ≤ a * stepPenalty σ E t := by
    have hcnt : (t : ℝ) ≤ (E : ℝ) * ((t / E + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ t hE).le
    have hgro := (PenaltyGrowth.squared_growth σ hδ hzero hrec (t / E + 1)).1
    apply joint_radius_bound (hpos t) hzero hδ (by exact_mod_cast Nat.succ_pos (t / E)) ha
      (hp.trans (mul_le_mul_of_nonneg_left hcnt (by positivity))) _ hinit
    simpa [stepPenalty, mul_comm, mul_left_comm, mul_assoc] using hgro
  have hwork (t : ℕ) := tangent_work_bound (p t) (g t) (d t) (hg t) (hextra t) (hkkt t)
  have hd (t : ℕ) (hp : ‖p t‖ ^ 2 ≤ (5 / 3 : ℝ) * M ^ 2 * t) : ‖d t‖ ≤ a := by
    have hb := (hwork t).2.trans (hrad t hp)
    rw [mul_comm a] at hb
    exact le_of_mul_le_mul_left hb (hpos t)
  have henergy (t : ℕ) : ‖p t‖ ^ 2 ≤ (5 / 3 : ℝ) * M ^ 2 * t := by
    induction t with
    | zero => simp [hp0]
    | succ t ih =>
      have hr := hd t ih
      have hinc := multiplier_increment (p t) (d t) (h t) (hpos t) hM hC hCa
        (hrad t ih) hr (hwork t).1 (hh t hr)
      rw [← hupdate t] at hinc
      rw [Nat.cast_succ]
      nlinarith only [ih, hinc, sq_nonneg (stepPenalty σ E t * ‖d t‖)]
  exact ⟨henergy n, (div_le_iff₀ (hpos n)).mpr (hrad n (henergy n)), hd n (henergy n)⟩

omit [InnerProductSpace ℝ V] in
/-- The true smooth data force and the auxiliary multiplier together satisfy
the norm bound used in the projected-client descent estimate. -/
theorem anchored_force_bound (g p : V) {M a σ : ℝ} (hσ : 0 < σ)
    (hg : ‖g‖ ≤ M) (hguard : (‖p‖ + M) / σ ≤ a) : ‖g + p‖ ≤ a * σ := by
  apply (norm_add_le _ _).trans
  linarith only [hg, (div_le_iff₀ hσ).mp hguard]

omit [InnerProductSpace ℝ V] in
/-- Sum the retained negative terms of the multiplier increment over the
first E steps. These steps all have round penalty σ 1. -/
theorem first_round_step_budget (σ : ℕ → ℝ) (p d : ℕ → V) (E : ℕ) {M : ℝ}
    (hp0 : p 0 = 0) (hinc : ∀ t < E,
      ‖p (t + 1)‖ ^ 2 - ‖p t‖ ^ 2 ≤ -(stepPenalty σ E t * ‖d t‖) ^ 2 / 4 + (5 / 3 : ℝ) * M ^ 2) :
    σ 1 ^ 2 * (∑ t ∈ Finset.range E, ‖d t‖ ^ 2) ≤ (20 / 3 : ℝ) * E * M ^ 2 := by
  have hpartial (m : ℕ) (hm : m ≤ E) :
      ‖p m‖ ^ 2 + σ 1 ^ 2 / 4 * (∑ t ∈ Finset.range m, ‖d t‖ ^ 2) ≤
        (5 / 3 : ℝ) * M ^ 2 * m := by
    induction m with
    | zero => simp [hp0]
    | succ t ih =>
      have ht : t < E := hm
      have hprevious := ih ht.le
      have h := hinc t ht
      simp only [stepPenalty, Nat.div_eq_of_lt ht, zero_add] at h
      rw [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith only [hprevious, h]
  nlinarith only [hpartial E le_rfl, sq_nonneg ‖p E‖]

open EndpointGeometry (project project_add_complement)

/-- Compare one tested tangent equation with the virtual multiplier obtained
from the preceding step. The normal at the preceding tangent space U only
enters through the variation of its projector to the current space T. -/
theorem adjacent_multiplier_comparison (T U : Submodule ℝ V)
    [T.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    (current previous pi metricError normal projectionError d previousD chord : V)
    {σ oldσ L LT a C b excess : ℝ} (hσ : 0 < σ) (ho : 0 ≤ oldσ) (hmono : oldσ ≤ σ)
    (hLT : 0 ≤ LT) (ha : 0 ≤ a) (hC : 0 ≤ C) (hexcess : 0 ≤ excess)
    (hd : d ∈ T) (hn : normal ∈ Uᗮ) (hprevious : ‖previousD‖ ≤ a)
    (hgrad : ‖current - previous‖ ≤ b + L * ‖chord‖)
    (hv : ‖metricError‖ ≤ σ / 8 * ‖previousD‖)
    (hnorm : ‖normal‖ ≤ a * oldσ) (hvar : ‖project T - project U‖ ≤ LT * ‖chord‖)
    (hproj : ‖projectionError‖ ≤ C * ‖previousD‖ ^ 2)
    (hpi : pi = -previous - metricError + normal + oldσ • projectionError)
    (hkkt : ⟪pi + current, d⟫_ℝ + σ * ‖d‖ ^ 2 + excess = 0) :
    ‖d‖ ≤ b / σ + (1 / 8 + C * a) * ‖previousD‖ + (L / σ + LT * a) * ‖chord‖ := by
  have hzero : project U normal = 0 := by
    change (U.orthogonalProjection normal : V) = 0
    rw [Submodule.orthogonalProjection_eq_zero_iff.mpr hn]
    rfl
  have hnormal : ‖project T normal‖ ≤ LT * ‖chord‖ * (a * σ) := by
    have h := (project T - project U).le_opNorm normal
    rw [ContinuousLinearMap.sub_apply, hzero, sub_zero] at h
    exact h.trans (mul_le_mul hvar (hnorm.trans (mul_le_mul_of_nonneg_left hmono ha))
      (norm_nonneg _) (mul_nonneg hLT (norm_nonneg _)))
  have hinner : ⟪project T normal, d⟫_ℝ = ⟪normal, d⟫_ℝ := by
    conv_rhs => rw [← project_add_complement T normal, inner_add_left]
    have hperp : project Tᗮ normal ∈ Tᗮ := (Tᗮ.orthogonalProjection normal).property
    rw [Submodule.inner_left_of_mem_orthogonal hd hperp, add_zero]
  let F := current - previous - metricError + project T normal + oldσ • projectionError
  have htest : ⟪(0 : V) + F, d⟫_ℝ + σ * ‖d‖ ^ 2 + excess = 0 := by
    rw [hpi] at hkkt
    simp only [F, zero_add, inner_add_left, inner_sub_left, inner_neg_left, hinner] at *
    linarith only [hkkt]
  have hstep := (tangent_work_bound (0 : V) F d le_rfl hexcess htest).2
  simp only [norm_zero, zero_add] at hstep
  have he : ‖projectionError‖ ≤ C * a * ‖previousD‖ := by
    nlinarith only [hproj, mul_le_mul_of_nonneg_left hprevious (mul_nonneg hC (norm_nonneg previousD))]
  have hscaled : ‖oldσ • projectionError‖ ≤ σ * (C * a * ‖previousD‖) := by
    rw [norm_smul, Real.norm_of_nonneg ho]
    exact mul_le_mul hmono he (norm_nonneg _) hσ.le
  have hforce : ‖F‖ ≤ b + L * ‖chord‖ + σ / 8 * ‖previousD‖ +
      LT * ‖chord‖ * (a * σ) + σ * (C * a * ‖previousD‖) := by
    unfold F
    linarith only [norm_sub_le (current - previous) metricError,
      norm_add_le (current - previous - metricError) (project T normal),
      norm_add_le (current - previous - metricError + project T normal) (oldσ • projectionError),
      hgrad, hv, hnormal, hscaled]
  apply le_of_mul_le_mul_left (a := σ) _ hσ
  calc
    σ * ‖d‖ ≤ _ := hstep.trans hforce
    _ = σ * (b / σ + (1 / 8 + C * a) * ‖previousD‖ + (L / σ + LT * a) * ‖chord‖) := by
      field_simp [ne_of_gt hσ]
      ring

/-- The same-round chord is at most twice the preceding step. At a reset,
the base-point chord is at most the broadcast drift plus the preceding
endpoint displacement, which is at most twice the square root of E S. -/
theorem adjacent_same_or_reset {d previous b σ c r χ distance broadcast E S : ℝ}
    (hprevious : 0 ≤ previous) (hχ : 0 ≤ χ) (hdist : 0 ≤ distance)
    (hr : r ≤ χ) (hc : c + 2 * χ ≤ 1 / 4)
    (hstep : d ≤ b / σ + c * previous + r * distance) :
    (distance ≤ 2 * previous → d ≤ previous / 4 + b / σ) ∧
    (distance ≤ broadcast + 2 * √(E * S) →
      d ≤ previous / 4 + b / σ + χ * (broadcast + 2 * √(E * S))) := by
  have hscale := mul_le_mul_of_nonneg_right hr hdist
  constructor
  · intro h
    nlinarith only [hstep, hscale, mul_le_mul_of_nonneg_left h hχ,
      mul_le_mul_of_nonneg_right hc hprevious]
  · intro h
    have hc' : c ≤ 1 / 4 := by linarith
    linarith only [hstep, hscale, mul_le_mul_of_nonneg_left h hχ,
      mul_le_mul_of_nonneg_right hc' hprevious]

/-- The coefficients used in the two comparison branches follow from the
parameter bounds in the common-penalty theorem. -/
theorem adjacent_parameter_margins {E σ L LT C a : ℝ} (hE : 1 ≤ E) (hσ : 0 < σ)
    (hC : C * a ≤ 1 / 32) (hLT : LT * a ≤ (1 / (64 * √E)) / 2)
    (hL : 2 * L ≤ (1 / (64 * √E)) * σ) :
    L / σ + LT * a ≤ 1 / (64 * √E) ∧
      (1 / 8 + C * a) + 2 * (1 / (64 * √E)) ≤ 1 / 4 := by
  have hroot : 1 ≤ √E := by simpa using (Real.sqrt_le_sqrt hE)
  have hden : (64 : ℝ) ≤ 64 * √E := by linarith only [hroot]
  have hχ : 1 / (64 * √E) ≤ (1 / 64 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hc : L / σ ≤ (1 / (64 * √E)) / 2 := by
    apply (div_le_iff₀ hσ).mpr
    linarith only [hL]
  constructor <;> linarith only [hC, hLT, hχ, hc]

end Convergence.ClientPenaltyInvariant

