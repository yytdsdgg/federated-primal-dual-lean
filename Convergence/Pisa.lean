import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PISA assumption transfer and local descent

The sample maps below represent ambient gradients. Their Lipschitz property is the
explicit PISA assumption; weighted and regularized batch bounds are proved from it.
No manifold existence theorem, stochastic unbiasedness, or global convergence claim
is encoded as an axiom. Local descent results start at the displayed scalar one-step
estimate; the geometric proof that supplies that estimate is a separate obligation.
-/

open scoped BigOperators

namespace Convergence.Pisa

section Batch

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The uniform weights of a nonempty finite mini-batch sum to one. -/
theorem uniform_weights_sum_one (s : Finset ι) (hs : s.Nonempty) :
    (∑ _i ∈ s, (s.card : ℝ)⁻¹) = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by
    simpa only [Nat.cast_ne_zero] using Finset.card_ne_zero.mpr hs
  simpa only [Finset.sum_const, nsmul_eq_mul] using mul_inv_cancel₀ hc

/-- A common sample-gradient bound also bounds its convex batch average. -/
theorem weighted_gradient_bound
    (s : Finset ι) (a : ι → ℝ) (g : ι → E) (G : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ G) : ‖∑ i ∈ s, a i • g i‖ ≤ G := by
  calc
    ‖∑ i ∈ s, a i • g i‖ ≤ ∑ i ∈ s, ‖a i • g i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, a i * G := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
      exact mul_le_mul_of_nonneg_left (hg i hi) (ha i hi)
    _ = G := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Convex combinations preserve a common ambient Lipschitz constant. -/
theorem weighted_gradient_lipschitz
    (s : Finset ι) (a : ι → ℝ) (g : ι → E → E) (c : ℝ) (Ω : Set E)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1)
    (hg : ∀ i ∈ s, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖g i x - g i y‖ ≤ c * ‖x - y‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖(∑ i ∈ s, a i • g i x) - ∑ i ∈ s, a i • g i y‖ ≤ c * ‖x - y‖ := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    ‖∑ i ∈ s, a i • (g i x - g i y)‖
        ≤ ∑ i ∈ s, ‖a i • (g i x - g i y)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, a i * (c * ‖x - y‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
      exact mul_le_mul_of_nonneg_left (hg i hi x hx y hy) (ha i hi)
    _ = c * ‖x - y‖ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The quadratic regularizer adds its nonnegative coefficient to the constant. -/
theorem regularized_gradient_lipschitz
    (g : E → E) (c t : ℝ) (ht : 0 ≤ t) {x y : E}
    (hg : ‖g x - g y‖ ≤ c * ‖x - y‖) :
    ‖(g x + t • x) - (g y + t • y)‖ ≤ (c + t) * ‖x - y‖ := by
  have heq : (g x + t • x) - (g y + t • y) =
      (g x - g y) + t • (x - y) := by rw [smul_sub]; abel
  rw [heq]
  calc
    ‖(g x - g y) + t • (x - y)‖ ≤ ‖g x - g y‖ + ‖t • (x - y)‖ := norm_add_le _ _
    _ ≤ c * ‖x - y‖ + t * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      exact add_le_add_right hg _
    _ = (c + t) * ‖x - y‖ := by ring

/-- Direct sample-to-regularized-batch transfer, with PISA's coefficient μ - λ. -/
theorem pisa_batch_lipschitz
    (s : Finset ι) (a : ι → ℝ) (g : ι → E → E) (c μ lam : ℝ) (Ω : Set E)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1) (hLam : lam ≤ μ)
    (hg : ∀ i ∈ s, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖g i x - g i y‖ ≤ c * ‖x - y‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖((∑ i ∈ s, a i • g i x) + (μ - lam) • x) -
      ((∑ i ∈ s, a i • g i y) + (μ - lam) • y)‖ ≤
      (c + (μ - lam)) * ‖x - y‖ := by
  exact regularized_gradient_lipschitz (fun z => ∑ i ∈ s, a i • g i z) c (μ - lam)
    (sub_nonneg.mpr hLam) (weighted_gradient_lipschitz s a g c Ω ha hsum hg hx hy)

omit [NormedSpace ℝ E] in
/-- PISA's factor 64 gives the explicit batch-gap constant 256 G². -/
theorem batch_gap_bound (u v : E) (G : ℝ) (hu : ‖u‖ ≤ G) (hv : ‖v‖ ≤ G) :
    64 * ‖u - v‖ ^ 2 ≤ 256 * G ^ 2 := by
  have hG : 0 ≤ G := (norm_nonneg u).trans hu
  have hdiff : ‖u - v‖ ≤ 2 * G := by
    calc
      ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ 2 * G := by linarith
  nlinarith [norm_nonneg (u - v)]

omit [NormedSpace ℝ E] in
/-- The pointwise batch bound passes to PISA's supremum over batches and points. -/
theorem batch_gap_sup_bound
    {B Y : Type*} [Nonempty B] [Nonempty Y] (g : B → Y → E) (G : ℝ)
    (hg : ∀ b y, ‖g b y‖ ≤ G) :
    64 * sSup (Set.range fun z : B × B × Y => ‖g z.1 z.2.2 - g z.2.1 z.2.2‖ ^ 2)
      ≤ 256 * G ^ 2 := by
  have hsup : sSup
      (Set.range fun z : B × B × Y => ‖g z.1 z.2.2 - g z.2.1 z.2.2‖ ^ 2)
      ≤ 4 * G ^ 2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨b, b', y⟩, rfl⟩
    have hb := batch_gap_bound (g b y) (g b' y) G (hg b y) (hg b' y)
    change ‖g b y - g b' y‖ ^ 2 ≤ 4 * G ^ 2
    linarith
  linarith

omit [NormedSpace ℝ E] in
/-- An ambient Lipschitz estimate at zero gives an explicit bound on a bounded ball. -/
theorem gradient_bound_from_origin (g : E → E) (x : E) (c R G₀ : ℝ)
    (hc : 0 ≤ c) (hx : ‖x‖ ≤ R) (hzero : ‖g 0‖ ≤ G₀)
    (hg : ‖g x - g 0‖ ≤ c * ‖x - 0‖) :
    ‖g x‖ ≤ G₀ + c * R := by
  simp only [sub_zero] at hg
  calc
    ‖g x‖ = ‖(g x - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖g x - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ c * ‖x‖ + G₀ := add_le_add hg hzero
    _ ≤ G₀ + c * R := by nlinarith

/-- Projector variation plus ambient smoothness yields tangent-gradient smoothness.
The projector bounds are explicit hypotheses; no tubular-neighborhood theorem is
claimed to be formalized by this result. -/
theorem projected_gradient_lipschitz
    (P : E → E →L[ℝ] E) (g : E → E) (x y : E) (r L G : ℝ)
    (hL : 0 ≤ L) (hP : ‖P x‖ ≤ 1) (hPd : ‖P x - P y‖ ≤ L * ‖x - y‖)
    (hg : ‖g x - g y‖ ≤ r * ‖x - y‖) (hG : ‖g y‖ ≤ G) :
    ‖P x (g x) - P y (g y)‖ ≤ (r + L * G) * ‖x - y‖ := by
  have heq : P x (g x) - P y (g y) =
      P x (g x - g y) + (P x - P y) (g y) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  have hfirst : ‖P x (g x - g y)‖ ≤ r * ‖x - y‖ := by
    calc
      ‖P x (g x - g y)‖ ≤ ‖P x‖ * ‖g x - g y‖ := (P x).le_opNorm _
      _ ≤ 1 * ‖g x - g y‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ ≤ r * ‖x - y‖ := by simpa using hg
  have hsecond : ‖(P x - P y) (g y)‖ ≤ L * ‖x - y‖ * G := by
    calc
      ‖(P x - P y) (g y)‖ ≤ ‖P x - P y‖ * ‖g y‖ := (P x - P y).le_opNorm _
      _ ≤ L * ‖x - y‖ * G :=
        mul_le_mul hPd hG (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
  rw [heq]
  calc
    ‖P x (g x - g y) + (P x - P y) (g y)‖
        ≤ ‖P x (g x - g y)‖ + ‖(P x - P y) (g y)‖ := norm_add_le _ _
    _ ≤ r * ‖x - y‖ + L * ‖x - y‖ * G := add_le_add hfirst hsecond
    _ = (r + L * G) * ‖x - y‖ := by ring

end Batch

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- With σₙ₊₁ = σₙ/γ, the normalized multiplier satisfies pₙ₊₁ = γpₙ + δₙ.
This theorem proves its bound from that vector recurrence and the displacement bound. -/
theorem normalized_dual_bound
    (p δ : ℕ → E) (γ D : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hD : 0 ≤ D)
    (hp0 : p 0 = 0) (hrec : ∀ n, p (n + 1) = γ • p n + δ n)
    (hδ : ∀ n, ‖δ n‖ ≤ D) : ∀ n, ‖p n‖ ≤ D / (1 - γ) := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ1
  have hfix : γ * (D / (1 - γ)) + D = D / (1 - γ) := by
    field_simp [ne_of_gt hden]
    ring
  intro n
  induction n with
  | zero => simpa [hp0] using div_nonneg hD hden.le
  | succ n ih =>
      rw [hrec]
      calc
        ‖γ • p n + δ n‖ ≤ ‖γ • p n‖ + ‖δ n‖ := norm_add_le _ _
        _ ≤ γ * ‖p n‖ + D := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
          exact add_le_add_left (hδ n) _
        _ ≤ γ * (D / (1 - γ)) + D := by
          exact add_le_add_right (mul_le_mul_of_nonneg_left ih hγ) _
        _ = D / (1 - γ) := hfix

end Dual

/-- The normalized multiplier bound yields the local coefficient lower bound.
Here `s` is σ at the new round, `p` bounds the old multiplier norm, and `aR` is
1 + C_P R. `hlarge` is the parameter inequality 2 C ≤ β_R σ. -/
theorem local_coefficient_bound
    (s CP G p A D L aR γ β C : ℝ) (hCP : 0 ≤ CP) (hγ1 : γ < 1)
    (hp : p ≤ s * γ * D / (1 - γ))
    (hβ : β = 1 - CP * D / (1 - γ) - aR ^ 2 / 2)
    (hC : C = CP * (G + A * D) + (L + A) / 2 * aR ^ 2)
    (hlarge : 2 * C ≤ β * s) :
    β * s / 2 ≤ s - CP * (G + p + (s + A) * D) - (L + s + A) / 2 * aR ^ 2 := by
  have hden : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ1)
  have hfix : s * γ * D / (1 - γ) + s * D = s * D / (1 - γ) := by
    field_simp [hden]
    ring
  have hb : G + p + (s + A) * D ≤ G + A * D + s * D / (1 - γ) := by
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hb hCP
  have heq : s - CP * (G + A * D + s * D / (1 - γ)) -
      (L + s + A) / 2 * aR ^ 2 = β * s - C := by
    rw [hβ, hC]
    field_simp [hden]
    ring
  calc
    β * s / 2 ≤ β * s - C := by linarith
    _ = s - CP * (G + A * D + s * D / (1 - γ)) -
        (L + s + A) / 2 * aR ^ 2 := heq.symm
    _ ≤ s - CP * (G + p + (s + A) * D) - (L + s + A) / 2 * aR ^ 2 := by
      linarith

/-- The Young inequality with the exact coefficient used in the local theorem. -/
theorem young_local (a e t : ℝ) (ha : 0 < a) :
    e * t ≤ a / 4 * t ^ 2 + e ^ 2 / a := by
  apply (mul_le_mul_left ha).mp
  have heq : a * (e ^ 2 / a) = e ^ 2 := by field_simp [ne_of_gt ha]
  nlinarith [sq_nonneg (a * t / 2 - e)]

/-- One-step absorption of the sample-gradient error. -/
theorem local_descent (d χ a e t : ℝ) (ha : 0 < a)
    (hχ : a / 2 ≤ χ) (hd : d ≤ -χ * t ^ 2 + e * t) :
    d ≤ -(a / 4) * t ^ 2 + e ^ 2 / a := by
  have hy := young_local a e t ha
  have hc := mul_le_mul_of_nonneg_right hχ (sq_nonneg t)
  nlinarith

/-- Finite telescoping: the one-step bound yields the stated E-step estimate. -/
theorem local_multistep_descent
    (q t e : ℕ → ℝ) (a ω : ℝ) (ha : 0 < a) (hω : 0 ≤ ω)
    (herror : ∀ k, 0 ≤ e k ∧ e k ≤ ω)
    (hstep : ∀ k, q (k + 1) - q k ≤ -(a / 2) * (t k) ^ 2 + e k * t k)
    (E : ℕ) :
    q E - q 0 ≤ -(a / 4) * (∑ k ∈ Finset.range E, (t k) ^ 2) +
      (E : ℝ) * ω ^ 2 / a := by
  induction E with
  | zero => simp
  | succ n ih =>
      have hone := local_descent (q (n + 1) - q n) (a / 2) a (e n) (t n)
        ha (le_refl _) (hstep n)
      have herr : (e n) ^ 2 / a ≤ ω ^ 2 / a := by
        apply div_le_div_of_nonneg_right _ ha.le
        rcases herror n with ⟨he0, heω⟩
        nlinarith
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        q (n + 1) - q 0 = (q n - q 0) + (q (n + 1) - q n) := by ring
        _ ≤ (-(a / 4) * (∑ k ∈ Finset.range n, (t k) ^ 2) +
            (n : ℝ) * ω ^ 2 / a) + (-(a / 4) * (t n) ^ 2 + (e n) ^ 2 / a) :=
          add_le_add ih hone
        _ ≤ (-(a / 4) * (∑ k ∈ Finset.range n, (t k) ^ 2) +
            (n : ℝ) * ω ^ 2 / a) + (-(a / 4) * (t n) ^ 2 + ω ^ 2 / a) := by
          linarith
        _ = _ := by ring

/-- The local sampling-error tail for geometric penalties is summable. -/
theorem geometric_error_summable (γ K : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun n : ℕ => K * γ ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => γ ^ n) :=
    summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hγ0])
  simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hgeom.mul_left (K * γ)

#print axioms uniform_weights_sum_one
#print axioms weighted_gradient_bound
#print axioms weighted_gradient_lipschitz
#print axioms regularized_gradient_lipschitz
#print axioms pisa_batch_lipschitz
#print axioms batch_gap_bound
#print axioms batch_gap_sup_bound
#print axioms gradient_bound_from_origin
#print axioms projected_gradient_lipschitz
#print axioms normalized_dual_bound
#print axioms local_coefficient_bound
#print axioms young_local
#print axioms local_descent
#print axioms local_multistep_descent
#print axioms geometric_error_summable

end Convergence.Pisa
