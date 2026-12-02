import Convergence.ServerSquareAudit
import Convergence.CurrentL1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar Moreau estimates for the entrywise one-norm and the last algebraic step
in the tangent-prox residual transfer. The geometric and stochastic estimates are
proved in the manuscript. -/
open scoped BigOperators InnerProductSpace

namespace Convergence.MoreauBounds

noncomputable section

/-- Scalar envelope written as a function of the absolute value of the coordinate. -/
def huberAbs (a eta : ℝ) : ℝ :=
  if a ≤ eta then a ^ 2 / (2 * eta) else a - eta / 2

def clippedMagnitude (a eta : ℝ) : ℝ := min (a / eta) 1

theorem scalar_value_bias (a eta : ℝ) (ha : 0 ≤ a) (he : 0 < eta) :
    0 ≤ a - huberAbs a eta ∧ a - huberAbs a eta ≤ eta / 2 := by
  unfold huberAbs
  split_ifs with h
  · have hrewrite : a - a ^ 2 / (2 * eta) = a * (2 * eta - a) / (2 * eta) := by
      field_simp [he.ne']
      ring
    rw [hrewrite]
    constructor
    · exact div_nonneg (mul_nonneg ha (by linarith)) (by positivity)
    · rw [div_le_iff₀ (by positivity : 0 < 2 * eta)]
      nlinarith [sq_nonneg (a - eta)]
  · constructor <;> linarith

/-- For a coordinate of absolute value a, the support gap is at most eta/4. -/
theorem scalar_support_gap (a eta : ℝ) (ha : 0 ≤ a) (he : 0 < eta) :
    0 ≤ a - a * clippedMagnitude a eta ∧
      a - a * clippedMagnitude a eta ≤ eta / 4 := by
  unfold clippedMagnitude
  by_cases h : a ≤ eta
  · rw [min_eq_left ((div_le_iff₀ he).mpr (by simpa using h))]
    have hrewrite : a - a * (a / eta) = a * (eta - a) / eta := by
      field_simp [he.ne']
      ring
    rw [hrewrite]
    constructor
    · exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr h)) he.le
    · rw [div_le_iff₀ he]
      nlinarith [sq_nonneg (2 * a - eta)]
  · rw [min_eq_right ((le_div_iff₀ he).mpr (by linarith))]
    constructor <;> linarith

/-- Minimization in the nonnegative scalar radius. The clipped sign supplies the
same minimizing coordinate as the input sign in the entrywise envelope. -/
theorem scalar_envelope_minimum (a eta : ℝ) (_ha : 0 ≤ a) (he : 0 < eta) :
    (∀ v : ℝ, 0 ≤ v → huberAbs a eta ≤ v + (a - v) ^ 2 / (2 * eta)) ∧
    huberAbs a eta = max (a - eta) 0 + (a - max (a - eta) 0) ^ 2 / (2 * eta) := by
  have hpos : 0 < 2 * eta := by positivity
  by_cases h : a ≤ eta
  · rw [huberAbs, if_pos h, max_eq_right (sub_nonpos.mpr h)]
    refine ⟨?_, by simp⟩
    intro v hv
    have hid : v + (a - v) ^ 2 / (2 * eta) =
        a ^ 2 / (2 * eta) + (v ^ 2 + 2 * v * (eta - a)) / (2 * eta) := by
      field_simp [he.ne']
      ring
    rw [hid]
    exact le_add_of_nonneg_right (div_nonneg
      (add_nonneg (sq_nonneg v) (mul_nonneg (by positivity) (sub_nonneg.mpr h))) hpos.le)
  · rw [huberAbs, if_neg h, max_eq_left (by linarith : 0 ≤ a - eta)]
    have hid (v : ℝ) : v + (a - v) ^ 2 / (2 * eta) =
        a - eta / 2 + (v - (a - eta)) ^ 2 / (2 * eta) := by
      field_simp [he.ne']
      ring
    refine ⟨?_, by rw [hid]; simp⟩
    intro v _
    rw [hid]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hpos.le)

/-- Sum of the scalar Huber values on the ambient coordinates. -/
def entrywiseEnvelope {n : ℕ} (x : Fin n → ℝ) (eta : ℝ) : ℝ :=
  ∑ j, huberAbs |x j| eta

theorem finite_value_bias {n : ℕ} (x : Fin n → ℝ) (eta : ℝ) (he : 0 < eta) :
    0 ≤ (∑ j, |x j|) - entrywiseEnvelope x eta ∧
    (∑ j, |x j|) - entrywiseEnvelope x eta ≤ n * eta / 2 := by
  unfold entrywiseEnvelope
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun j _ => (scalar_value_bias _ _ (abs_nonneg (x j)) he).1), ?_⟩
  calc
    _ ≤ ∑ _j : Fin n, eta / 2 := Finset.sum_le_sum
      (fun j _ => (scalar_value_bias _ _ (abs_nonneg (x j)) he).2)
    _ = _ := by simp; ring

theorem finite_support_gap {n : ℕ} (x : Fin n → ℝ) (eta : ℝ) (he : 0 < eta) :
    0 ≤ ∑ j, (|x j| - |x j| * clippedMagnitude |x j| eta) ∧
    (∑ j, (|x j| - |x j| * clippedMagnitude |x j| eta)) ≤ n * eta / 4 := by
  refine ⟨Finset.sum_nonneg (fun j _ => (scalar_support_gap _ _ (abs_nonneg (x j)) he).1), ?_⟩
  calc
    _ ≤ ∑ _j : Fin n, eta / 4 := Finset.sum_le_sum
      (fun j _ => (scalar_support_gap _ _ (abs_nonneg (x j)) he).2)
    _ = _ := by simp; ring

/-- The signed coordinate slopes of the Huber envelope. -/
def clippedVector {n : ℕ} (x : CurrentL1.Vec n) (eta : ℝ) : CurrentL1.Vec n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j =>
    if 0 ≤ x j then clippedMagnitude |x j| eta else -clippedMagnitude |x j| eta)

/-- Dual feasibility of the clipped vector at every test point. -/
theorem clipped_dual_feasible {n : ℕ} (x z : CurrentL1.Vec n) (eta : ℝ) (he : 0 < eta) :
    ⟪clippedVector x eta, z⟫_ℝ ≤ CurrentL1.l1 z := by
  have hnon (j : Fin n) : 0 ≤ clippedMagnitude |x j| eta :=
    le_min (div_nonneg (abs_nonneg _) he.le) zero_le_one
  have hmax (j : Fin n) : clippedMagnitude |x j| eta ≤ 1 := min_le_right _ _
  have hclip (j : Fin n) : |clippedVector x eta j| ≤ 1 := by
    simp only [clippedVector, WithLp.equiv_symm_pi_apply]
    split <;> simp [abs_of_nonneg (hnon j), hmax j]
  have hcoord (j : Fin n) : z j * clippedVector x eta j ≤ |z j| := by
    calc
      _ ≤ |z j * clippedVector x eta j| := le_abs_self _
      _ = |z j| * |clippedVector x eta j| := abs_mul _ _
      _ ≤ |z j| * 1 := mul_le_mul_of_nonneg_left (hclip j) (abs_nonneg _)
      _ = _ := mul_one _
  simpa only [CurrentL1.l1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoord j)

theorem clipped_gap_bound {n : ℕ} (x : CurrentL1.Vec n) (eta : ℝ) (he : 0 < eta) :
    0 ≤ CurrentL1.l1 x - ⟪clippedVector x eta, x⟫_ℝ ∧
      CurrentL1.l1 x - ⟪clippedVector x eta, x⟫_ℝ ≤ n * eta / 4 := by
  have hprod (j : Fin n) : x j * clippedVector x eta j = |x j| * clippedMagnitude |x j| eta := by
    simp only [clippedVector, WithLp.equiv_symm_pi_apply]
    split_ifs with hj
    · simp [abs_of_nonneg hj]
    · simp [abs_of_neg (lt_of_not_ge hj)]
  simpa only [CurrentL1.l1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_sub_distrib, hprod] using finite_support_gap (fun j => x j) eta he

/-- The clipped vector gives a global approximate subgradient. -/
theorem clipped_support {n : ℕ} (x : CurrentL1.Vec n) (eta : ℝ) (he : 0 < eta) :
    CurrentComposite.IsEpsSubgradient CurrentL1.l1 x (clippedVector x eta) (n * eta / 4) := by
  intro z
  have hz := clipped_dual_feasible x z eta he
  have hinner := (clipped_gap_bound x eta he).2
  rw [inner_sub_right]
  linarith

/-- The sharper pointwise residual inequality, using the actual support gap. -/
theorem pointwise_residual_of_kkt {n : ℕ} (s g d zeta A : CurrentL1.Vec n)
    (T : Submodule ℝ (CurrentL1.Vec n)) (beta mu eta : ℝ)
    (hb : 0 < beta) (hm : 0 ≤ mu) (he : 0 < eta) (hd : d ∈ T)
    (hsub : CurrentComposite.IsSubgradient CurrentL1.l1 (s + d) zeta)
    (hkkt : ∀ v ∈ T, ⟪g + beta • d + mu • zeta, v⟫_ℝ = 0)
    (hA : ∀ v ∈ T, ⟪A, v⟫_ℝ = ⟪g + mu • clippedVector s eta, v⟫_ℝ) :
    (beta * ‖d‖) ^ 2 ≤ ‖A‖ * (beta * ‖d‖) +
      beta * mu * (CurrentL1.l1 s - ⟪clippedVector s eta, s⟫_ℝ) := by
  have hgrowth := CurrentComposite.model_growth_of_kkt CurrentL1.l1 s g d zeta T beta mu hm hd
    hsub hkkt 0 T.zero_mem
  simp only [CurrentComposite.compositeModel, inner_zero_right, norm_zero, zero_pow, mul_zero,
    zero_add, add_zero, zero_sub, norm_neg] at hgrowth
  have hdual := clipped_dual_feasible s (s + d) eta he
  rw [inner_add_right] at hdual
  have hscaled := mul_le_mul_of_nonneg_left hdual hm
  have hproj := hA d hd
  simp only [inner_add_left, real_inner_smul_left] at hproj
  have hnorm := (abs_le.mp (abs_real_inner_le_norm A d)).1
  have hen : beta * ‖d‖ ^ 2 ≤ ‖A‖ * ‖d‖ +
      mu * (CurrentL1.l1 s - ⟪clippedVector s eta, s⟫_ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hen hb.le]

/-- Original squared tangent-prox residual at the same point, under the exact tangent KKT
certificate and the defining inner-product property of the tangent projection. -/
theorem squared_residual_of_kkt {n : ℕ} (s g d zeta A : CurrentL1.Vec n)
    (T : Submodule ℝ (CurrentL1.Vec n)) (beta mu eta : ℝ)
    (hb : 0 < beta) (hm : 0 ≤ mu) (he : 0 < eta) (hd : d ∈ T)
    (hsub : CurrentComposite.IsSubgradient CurrentL1.l1 (s + d) zeta)
    (hkkt : ∀ v ∈ T, ⟪g + beta • d + mu • zeta, v⟫_ℝ = 0)
    (hA : ∀ v ∈ T, ⟪A, v⟫_ℝ = ⟪g + mu • clippedVector s eta, v⟫_ℝ) :
    (beta * ‖d‖) ^ 2 ≤ ‖A‖ ^ 2 + beta * mu * n * eta / 2 := by
  have h := CurrentComposite.stationarity_certificate CurrentL1.l1 s g d zeta
    (clippedVector s eta) A T beta mu (n * eta / 4) hb hm hd hsub hkkt
    (clipped_support s eta he) hA
  linarith

/-- Complete the two quadratic terms of the frozen server model in displacement coordinates. -/
theorem weighted_square {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x d : V) (b t : ℝ) (htot : b + t ≠ 0) :
    b / 2 * ‖x - d‖ ^ 2 + t / 2 * ‖x‖ ^ 2 =
    (b + t) / 2 * ‖x - (b / (b + t)) • d‖ ^ 2 + b * t / (2 * (b + t)) * ‖d‖ ^ 2 := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  field_simp [htot]
  ring

/-- Convert the squared residual inequality into an additive residual estimate. -/
theorem residual_transfer {g r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (h : g ^ 2 ≤ r * g + e ^ 2) : g ≤ r + e := by
  by_contra! hc
  nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < g + e by linarith),
    mul_nonneg hr he]

/-- Residual bound after the tangent optimality and support inequalities have been combined. -/
theorem residual_of_support {b mu d a gap n eta : ℝ}
    (hb : 0 ≤ b) (hm : 0 ≤ mu) (ha : 0 ≤ a) (hn : 0 ≤ n) (he : 0 ≤ eta)
    (hgap : gap ≤ n * eta / 4) (hmodel : b * d ^ 2 ≤ a * d + mu * gap) :
    b * d ≤ a + Real.sqrt (b * mu * n * eta) / 2 := by
  apply residual_transfer ha (by positivity : 0 ≤ Real.sqrt (b * mu * n * eta) / 2)
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ b * mu * n * eta)
  nlinarith [mul_le_mul_of_nonneg_left hmodel hb,
    mul_le_mul_of_nonneg_left hgap (mul_nonneg hb hm)]

/-- One smooth client block with fixed server point and ambient multiplier. -/
def clientBlock {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H h : V → ℝ) (mu lam sigma : ℝ) (s pi w : V) : ℝ :=
  H w + (mu - lam) * h w + ⟪pi, w - s⟫_ℝ + sigma / 2 * ‖w - s‖ ^ 2

/-- Tangent quadratic after freezing the soft threshold at the linearization point. -/
def tangentQuadratic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V) (B : V →ₗ[ℝ] V) (u : V) : ℝ := ⟪a, u⟫_ℝ + ⟪B u, u⟫_ℝ / 2

/-- The tangent KKT equation gives the exact quadratic gap, for any self-adjoint metric. -/
theorem tangent_quadratic_gap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Submodule ℝ V) (a : V) (B : V →ₗ[ℝ] V) (d u : V) (hd : d ∈ T) (hu : u ∈ T)
    (hsym : ∀ v z : V, ⟪B v, z⟫_ℝ = ⟪v, B z⟫_ℝ)
    (hkkt : ∀ v ∈ T, ⟪a + B d, v⟫_ℝ = 0) :
    tangentQuadratic a B u - tangentQuadratic a B d = ⟪B (u - d), u - d⟫_ℝ / 2 := by
  have hlin := hkkt (u - d) (T.sub_mem hu hd)
  rw [inner_add_left, inner_sub_right, inner_sub_right] at hlin
  have hcross : ⟪B u, d⟫_ℝ = ⟪B d, u⟫_ℝ := (hsym u d).trans (real_inner_comm _ _)
  simp only [tangentQuadratic, map_sub, inner_sub_left, inner_sub_right]
  linarith

theorem majorization_step {fx fs qx qs drop : ℝ}
    (hupper : fx ≤ qx) (htouch : qs = fs) (hstep : qx + drop ≤ qs) :
    fx + drop ≤ fs := by linarith

end

end Convergence.MoreauBounds
