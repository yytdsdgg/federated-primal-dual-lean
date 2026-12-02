import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection growth and finite-step stationarity certificates

This file proves the algebraic and order-theoretic steps in the independent convergence chapter.
The normal-chord estimate is an explicit geometric premise; this file does not assert or axiomatize
the tubular-neighborhood theorem. Likewise, the accumulated error closure is a conditional premise,
not a claimed property of the current local primal-dual iteration.
-/

open scoped BigOperators InnerProductSpace Topology
open Filter

namespace Convergence.Certificates

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparing a nearest point with the current feasible point gives the key inner-product bound. -/
theorem nearest_point_inner_bound (z p : E) (h : ℝ) (hh : 0 < h)
    (hnearest : ‖h • z - p‖ ^ 2 ≤ ‖h • z‖ ^ 2) :
    ‖p‖ ^ 2 / (2 * h) ≤ ⟪z, p⟫_ℝ := by
  have hexpand := norm_sub_sq_real (h • z) p
  simp only [real_inner_smul_left] at hexpand
  apply (div_le_iff₀ (show 0 < 2 * h by positivity)).2
  nlinarith

/-- The projection remainder from normal-chord and tangent-projector variation estimates. -/
theorem projection_remainder (P Q : E →L[ℝ] E) (u p n : E) (CN LT : ℝ)
    (hCN : 0 ≤ CN) (hLT : 0 ≤ LT) (hu : u = p + n) (hn : ‖n‖ ≤ ‖u‖)
    (hQ : Q n = 0) (hchord : ‖p - P p‖ ≤ CN * ‖p‖ ^ 2)
    (hvariation : ‖P - Q‖ ≤ LT * ‖p‖) :
    ‖p - P u‖ ≤ (4 * CN + 2 * LT) * ‖u‖ ^ 2 := by
  have hp : ‖p‖ ≤ 2 * ‖u‖ := by
    have hid : p = u - n := by rw [hu]; abel
    calc
      ‖p‖ = ‖u - n‖ := congrArg norm hid
      _ ≤ ‖u‖ + ‖n‖ := norm_sub_le _ _
      _ ≤ 2 * ‖u‖ := by linarith
  have hPn : ‖P n‖ ≤ LT * ‖p‖ * ‖n‖ := by
    calc
      ‖P n‖ = ‖(P - Q) n‖ := by simp [hQ]
      _ ≤ ‖P - Q‖ * ‖n‖ := (P - Q).le_opNorm n
      _ ≤ LT * ‖p‖ * ‖n‖ := mul_le_mul_of_nonneg_right hvariation (norm_nonneg _)
  have hid : p - P u = (p - P p) - P n := by rw [hu, map_add]; abel
  have htriangle : ‖p - P u‖ ≤ ‖p - P p‖ + ‖P n‖ := by
    rw [hid]
    exact norm_sub_le _ _
  have hp2 : ‖p‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg p) hp]
  have hpn : ‖p‖ * ‖n‖ ≤ 2 * ‖u‖ * ‖u‖ :=
    mul_le_mul hp hn (norm_nonneg n) (by positivity)
  have hc := mul_le_mul_of_nonneg_left hp2 hCN
  have ht := mul_le_mul_of_nonneg_left hpn hLT
  nlinarith

/-- The projected direction is controlled by the actual displacement. -/
theorem projected_displacement_bound (P Q : E →L[ℝ] E) (u p n : E) (LT R : ℝ)
    (hLT : 0 ≤ LT) (hu : u = p + n) (hQ : Q n = 0) (hn : ‖n‖ ≤ R)
    (hcontract : ‖P p‖ ≤ ‖p‖) (hvariation : ‖P - Q‖ ≤ LT * ‖p‖) :
    ‖P u‖ ≤ (1 + LT * R) * ‖p‖ := by
  have hPn : ‖P n‖ ≤ LT * ‖p‖ * R := by
    calc
      ‖P n‖ = ‖(P - Q) n‖ := by simp [hQ]
      _ ≤ ‖P - Q‖ * ‖n‖ := (P - Q).le_opNorm n
      _ ≤ LT * ‖p‖ * ‖n‖ := mul_le_mul_of_nonneg_right hvariation (norm_nonneg _)
      _ ≤ LT * ‖p‖ * R := mul_le_mul_of_nonneg_left hn (by positivity)
  calc
    ‖P u‖ = ‖P p + P n‖ := by rw [hu, map_add]
    _ ≤ ‖P p‖ + ‖P n‖ := norm_add_le _ _
    _ ≤ ‖p‖ + LT * ‖p‖ * R := add_le_add hcontract hPn
    _ = (1 + LT * R) * ‖p‖ := by ring

/-- The normal-chord estimate implies the exact quadratic-growth lower bound. -/
theorem projection_quadratic_growth (x q c : E) (C : ℝ)
    (hnormal : ⟪x - q, c - q⟫_ℝ ≤ C * ‖c - q‖ * ‖x - q‖ ^ 2) :
    (1 - 2 * C * ‖c - q‖) * ‖x - q‖ ^ 2 ≤ ‖x - c‖ ^ 2 - ‖q - c‖ ^ 2 := by
  have hsub : x - c = (x - q) - (c - q) := by abel
  have hexpand := norm_sub_sq_real (x - q) (c - q)
  rw [← hsub] at hexpand
  rw [norm_sub_rev q c]
  nlinarith

/-- Strict quadratic growth proves both global minimality on the given set and uniqueness. -/
theorem projection_unique_of_normal_chord (M : Set E) (q c : E) (C : ℝ)
    (hq : q ∈ M)
    (hsmall : 2 * C * ‖c - q‖ < 1)
    (hnormal : ∀ x ∈ M, ⟪x - q, c - q⟫_ℝ ≤ C * ‖c - q‖ * ‖x - q‖ ^ 2) :
    q ∈ M ∧ (∀ x ∈ M, ‖q - c‖ ^ 2 ≤ ‖x - c‖ ^ 2) ∧
      (∀ x ∈ M, ‖x - c‖ ^ 2 ≤ ‖q - c‖ ^ 2 → x = q) := by
  have ha : 0 < 1 - 2 * C * ‖c - q‖ := by linarith
  refine ⟨hq, ?_, ?_⟩
  · intro x hx
    have hg := projection_quadratic_growth x q c C (hnormal x hx)
    have hp := mul_nonneg ha.le (sq_nonneg ‖x - q‖)
    linarith
  · intro x hx hminimal
    have hg := projection_quadratic_growth x q c C (hnormal x hx)
    have hprod : (1 - 2 * C * ‖c - q‖) * ‖x - q‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖x - q‖ ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      apply (mul_le_mul_left ha).mp
      simpa using hprod
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

omit [InnerProductSpace ℝ E] in
/-- Completing the square transfers the unique nearest-point property to the server objective. -/
theorem unique_quadratic_server_minimizer (M : Set E) (q c : E) (a C : ℝ)
    (hq : q ∈ M) (ha : 0 < a)
    (hminimum : ∀ x ∈ M, ‖q - c‖ ^ 2 ≤ ‖x - c‖ ^ 2)
    (hunique : ∀ x ∈ M, ‖x - c‖ ^ 2 ≤ ‖q - c‖ ^ 2 → x = q) :
    q ∈ M ∧ (∀ x ∈ M, C + a / 2 * ‖q - c‖ ^ 2 ≤ C + a / 2 * ‖x - c‖ ^ 2) ∧
      (∀ x ∈ M, C + a / 2 * ‖x - c‖ ^ 2 ≤ C + a / 2 * ‖q - c‖ ^ 2 → x = q) := by
  refine ⟨hq, ?_, ?_⟩
  · intro x hx
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hminimum x hx) (by positivity)) C
  · intro x hx h
    apply hunique x hx
    have hcoeff : 0 < a / 2 := by positivity
    exact (mul_le_mul_left hcoeff).mp ((add_le_add_iff_left C).mp h)

end Projection

section Descent

/-- Squaring the tangent-gradient/displacement relation yields the factor 2 in the certificate. -/
theorem gradient_displacement_sq (h K p g r : ℝ) (hh : 0 < h) (hK : 0 < K)
    (hg : 0 ≤ g) (hrelation : h * g ≤ h * r + K * p) :
    h ^ 2 * g ^ 2 / (2 * K ^ 2) - h ^ 2 * r ^ 2 / K ^ 2 ≤ p ^ 2 := by
  have hs : (h * g) ^ 2 ≤ (h * r + K * p) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (mul_nonneg hh.le hg) hrelation
  have hmain : h ^ 2 * g ^ 2 ≤ 2 * K ^ 2 * p ^ 2 + 2 * h ^ 2 * r ^ 2 := by
    nlinarith [sq_nonneg (h * r - K * p)]
  have hdiv : h ^ 2 * g ^ 2 / (2 * K ^ 2) ≤ p ^ 2 + h ^ 2 * r ^ 2 / K ^ 2 := by
    apply (div_le_iff₀ (show 0 < 2 * K ^ 2 by positivity)).2
    convert hmain using 1
    field_simp [ne_of_gt hK]
    ring
  linarith

/-- Young's inequality with the precise coefficient used for the projected server step. -/
theorem server_young (h p r : ℝ) (hh : 0 < h) :
    r * p ≤ p ^ 2 / (8 * h) + 2 * h * r ^ 2 := by
  calc
    r * p ≤ (p ^ 2 + 16 * h ^ 2 * r ^ 2) / (8 * h) := by
      apply (le_div_iff₀ (show 0 < 8 * h by positivity)).2
      nlinarith [sq_nonneg (p - 4 * h * r)]
    _ = p ^ 2 / (8 * h) + 2 * h * r ^ 2 := by
      field_simp [ne_of_gt hh]
      ring

/-- The server decrease before converting displacement to gradient norm. -/
theorem server_displacement_descent (f h p r a : ℝ) (hh : 0 < h)
    (ha : (1 : ℝ) / 4 ≤ a)
    (hd : f ≤ -(a / h) * p ^ 2 + r * p) :
    f ≤ -p ^ 2 / (8 * h) + 2 * h * r ^ 2 := by
  have hcoef : (1 / 4 : ℝ) / h ≤ a / h := div_le_div_of_nonneg_right ha hh.le
  have hprod := mul_le_mul_of_nonneg_right hcoef (sq_nonneg p)
  have hy := server_young h p r hh
  have hid : -((1 / 4 : ℝ) / h) * p ^ 2 + p ^ 2 / (8 * h) =
      -p ^ 2 / (8 * h) := by ring
  linarith

/-- The published constants c₀ = 1/(16 K²), c₁ = 4 + 1/(4 K²). -/
theorem server_certificate_constants (f h K p g r e : ℝ) (hh : 0 < h) (hK : 0 < K)
    (hd : f ≤ -p ^ 2 / (8 * h) + 2 * h * r ^ 2)
    (hp : h ^ 2 * g ^ 2 / (2 * K ^ 2) - h ^ 2 * r ^ 2 / K ^ 2 ≤ p ^ 2)
    (he : r ^ 2 ≤ 2 * e ^ 2) :
    f ≤ -h * g ^ 2 / (16 * K ^ 2) + (4 + 1 / (4 * K ^ 2)) * h * e ^ 2 := by
  calc
    f ≤ -p ^ 2 / (8 * h) + 2 * h * r ^ 2 := hd
    _ ≤ -(h ^ 2 * g ^ 2 / (2 * K ^ 2) - h ^ 2 * r ^ 2 / K ^ 2) / (8 * h) +
        2 * h * r ^ 2 := by
      exact add_le_add_right
        (by simpa only [neg_div] using
          neg_le_neg (div_le_div_of_nonneg_right hp (show 0 ≤ 8 * h by positivity))) _
    _ = -h * g ^ 2 / (16 * K ^ 2) + (2 + 1 / (8 * K ^ 2)) * h * r ^ 2 := by
      field_simp [ne_of_gt hh, ne_of_gt hK]
      ring
    _ ≤ -h * g ^ 2 / (16 * K ^ 2) + (2 + 1 / (8 * K ^ 2)) * h * (2 * e ^ 2) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity)) _
    _ = -h * g ^ 2 / (16 * K ^ 2) + (4 + 1 / (4 * K ^ 2)) * h * e ^ 2 := by
      ring

/-- Combining displacement descent, the tangent relation, and the robust-error budget. -/
theorem projected_server_certificate (f h K p g r e a : ℝ) (hh : 0 < h) (hK : 0 < K)
    (hg : 0 ≤ g) (ha : (1 : ℝ) / 4 ≤ a)
    (hd : f ≤ -(a / h) * p ^ 2 + r * p)
    (hrelation : h * g ≤ h * r + K * p) (he : r ^ 2 ≤ 2 * e ^ 2) :
    f ≤ -h * g ^ 2 / (16 * K ^ 2) + (4 + 1 / (4 * K ^ 2)) * h * e ^ 2 := by
  exact server_certificate_constants f h K p g r e hh hK
    (server_displacement_descent f h p r a hh ha hd)
    (gradient_displacement_sq h K p g r hh hK hg hrelation) he

end Descent

section Accumulation

/-- Exact finite telescoping; no stochastic independence is used. -/
theorem finite_descent_sum (f h g e : ℕ → ℝ) (c₀ c₁ : ℝ)
    (hstep : ∀ n, f (n + 1) ≤ f n - c₀ * h n * (g n) ^ 2 + c₁ * h n * (e n) ^ 2)
    (T : ℕ) :
    c₀ * (∑ n ∈ Finset.range T, h n * (g n) ^ 2) ≤ f 0 - f T +
      c₁ * (∑ n ∈ Finset.range T, h n * (e n) ^ 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Finset.sum_range_succ]
    have hs := hstep T
    nlinarith

/-- Positive-weight normalization of a finite descent budget. -/
theorem divide_budget (S B c H : ℝ) (hc : 0 < c) (hH : 0 < H) (hb : c * S ≤ B) :
    S / H ≤ B / (c * H) := by
  apply (div_le_div_iff₀ hH (mul_pos hc hH)).2
  nlinarith [mul_le_mul_of_nonneg_right hb hH.le]

/-- The finite-step certificate in the chapter, with the residual kept explicitly. -/
theorem finite_stationarity_certificate (f h g e : ℕ → ℝ) (c₀ c₁ fstar : ℝ)
    (hc₀ : 0 < c₀)
    (hstep : ∀ n, f (n + 1) ≤ f n - c₀ * h n * (g n) ^ 2 + c₁ * h n * (e n) ^ 2)
    (T : ℕ) (hH : 0 < ∑ n ∈ Finset.range T, h n) (hlower : fstar ≤ f T) :
    (∑ n ∈ Finset.range T, h n * (g n) ^ 2) / (∑ n ∈ Finset.range T, h n) ≤
      (f 0 - fstar) / (c₀ * (∑ n ∈ Finset.range T, h n)) +
      (c₁ / c₀) * ((∑ n ∈ Finset.range T, h n * (e n) ^ 2) /
        (∑ n ∈ Finset.range T, h n)) := by
  have hs := finite_descent_sum f h g e c₀ c₁ hstep T
  have hb : c₀ * (∑ n ∈ Finset.range T, h n * (g n) ^ 2) ≤ f 0 - fstar +
      c₁ * (∑ n ∈ Finset.range T, h n * (e n) ^ 2) := by linarith
  convert divide_budget _ _ _ _ hc₀ hH hb using 1
  field_simp [ne_of_gt hc₀, ne_of_gt hH]

/-- Residual absorption is conditional; proving its premise for the algorithm remains open. -/
theorem conditional_residual_absorption (S E D A ρ gap c₀ c₁ H : ℝ)
    (hc₁ : 0 ≤ c₁) (hH : 0 < H) (hc : 0 < c₀ - c₁ * ρ)
    (hbudget : c₀ * S ≤ gap + c₁ * E) (hclosure : E ≤ A + ρ * S + D) :
    S / H ≤ (gap + c₁ * A) / ((c₀ - c₁ * ρ) * H) +
      (c₁ / (c₀ - c₁ * ρ)) * (D / H) := by
  have hb : (c₀ - c₁ * ρ) * S ≤ gap + c₁ * A + c₁ * D := by
    nlinarith [mul_le_mul_of_nonneg_left hclosure hc₁]
  convert divide_budget _ _ _ _ hc hH hb using 1
  field_simp [ne_of_gt hc, ne_of_gt hH]

/-- One actual iterate has gradient square no larger than the positive weighted average. -/
theorem exists_iterate_le_weighted_average (h g : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (hh : ∀ n < T, 0 < h n) :
    ∃ n < T, (g n) ^ 2 ≤
      (∑ k ∈ Finset.range T, h k * (g k) ^ 2) / (∑ k ∈ Finset.range T, h k) := by
  have hnonempty : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  have hH : 0 < ∑ k ∈ Finset.range T, h k :=
    Finset.sum_pos (fun k hk => hh k (Finset.mem_range.mp hk)) hnonempty
  let B := (∑ k ∈ Finset.range T, h k * (g k) ^ 2) /
    (∑ k ∈ Finset.range T, h k)
  have hsum : (∑ k ∈ Finset.range T, h k * (g k) ^ 2) ≤
      ∑ k ∈ Finset.range T, h k * B := by
    rw [← Finset.sum_mul]
    dsimp [B]
    rw [mul_div_cancel₀ _ (ne_of_gt hH)]
  obtain ⟨n, hn, hle⟩ := Finset.exists_le_of_sum_le hnonempty hsum
  exact ⟨n, Finset.mem_range.mp hn, (mul_le_mul_left (hh n (Finset.mem_range.mp hn))).mp hle⟩

/-- The final limit passage is valid once the explicit residual budget has been proved. -/
theorem vanishing_weighted_certificate (a H residual : ℕ → ℝ) (C D : ℝ)
    (hnonneg : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, a n ≤ C / H n + D * residual n)
    (hH : Tendsto H atTop atTop) (hres : Tendsto residual atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  apply squeeze_zero hnonneg hbound
  simpa using (hH.const_div_atTop C).add (tendsto_const_nhds.mul hres)

end Accumulation

end Convergence.Certificates

#print axioms Convergence.Certificates.projection_quadratic_growth
#print axioms Convergence.Certificates.nearest_point_inner_bound
#print axioms Convergence.Certificates.projection_remainder
#print axioms Convergence.Certificates.projected_displacement_bound
#print axioms Convergence.Certificates.projection_unique_of_normal_chord
#print axioms Convergence.Certificates.unique_quadratic_server_minimizer
#print axioms Convergence.Certificates.server_young
#print axioms Convergence.Certificates.gradient_displacement_sq
#print axioms Convergence.Certificates.server_displacement_descent
#print axioms Convergence.Certificates.server_certificate_constants
#print axioms Convergence.Certificates.projected_server_certificate
#print axioms Convergence.Certificates.finite_descent_sum
#print axioms Convergence.Certificates.divide_budget
#print axioms Convergence.Certificates.finite_stationarity_certificate
#print axioms Convergence.Certificates.conditional_residual_absorption
#print axioms Convergence.Certificates.exists_iterate_le_weighted_average
#print axioms Convergence.Certificates.vanishing_weighted_certificate
