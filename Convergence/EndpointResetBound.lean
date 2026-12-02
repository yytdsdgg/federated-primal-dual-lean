import Convergence.MoreauBudget

/-! Endpoint reset in the common-penalty proof. The geometric inputs are the
normal chord estimates at the last local base and endpoint. The sampled error
and the metric remainder are bounded separately before summing over clients. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Convergence.EndpointResetBound

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Client augmented block at fixed anchor, multiplier and penalty. -/
def anchored (F : V → ℝ) (anchor multiplier : V) (σ : ℝ) (z : V) : ℝ :=
  F z + ⟪multiplier, z - anchor⟫_ℝ + σ / 2 * ‖z - anchor‖ ^ 2

/-- Exact contribution of the last multiplier update and the new quadratic penalty. -/
theorem dual_penalty_identity (F : V → ℝ) (s π z : V) (σ τ : ℝ) :
    anchored F s (π + τ • (z - s)) τ z =
      anchored F s π σ z + (τ + (τ - σ) / 2) * ‖z - s‖ ^ 2 := by
  simp only [anchored, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Reverse smooth expansion at the new endpoint, with the gradient of the entire block. -/
theorem reverse_block (F : V → ℝ) (s π old z g : V) {σ L : ℝ}
    (hF : -⟪g, z - old⟫_ℝ - L / 2 * ‖z - old‖ ^ 2 ≤ F old - F z) :
    (σ - L) / 2 * ‖z - old‖ ^ 2 - ⟪g + π + σ • (z - s), z - old⟫_ℝ ≤
      anchored F s π σ old - anchored F s π σ z := by
  have he : old - s = (z - s) - (z - old) := by abel
  simp only [anchored, he, inner_sub_right, inner_add_left, real_inner_smul_left,
    norm_sub_sq_real] at hF ⊢
  linarith

/-- The previous normal is tested on two chords from its base. -/
theorem two_chords (v old y z : V) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hmove : ‖z - y‖ ≤ 2*d)
    (hold : |⟪v, old - y⟫_ℝ| ≤ c * ‖old - y‖ ^ 2)
    (hnew : |⟪v, z - y⟫_ℝ| ≤ c * ‖z - y‖ ^ 2) :
    |⟪v, z - old⟫_ℝ| ≤ c * (2 * ‖z-old‖ ^ 2 + 12*d^2) := by
  have hj : old - y = (z-y) - (z-old) := by abel
  have ht : ‖old-y‖ ≤ 2*d + ‖z-old‖ := by
    rw [hj]
    exact (norm_sub_le _ _).trans (by linarith)
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans ht)).mpr ht
  have hnewSq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*d)).mpr hmove
  have hcoeff : ‖z-y‖^2 + ‖old-y‖^2 ≤ 2*‖z-old‖^2 + 12*d^2 := by
    nlinarith only [hsq, hnewSq, sq_nonneg (‖z-old‖ - 2*d)]
  have hp : z-old = (z-y)-(old-y) := by abel
  calc
    |⟪v, z-old⟫_ℝ| = |⟪v, z-y⟫_ℝ - ⟪v, old-y⟫_ℝ| := by
      conv_lhs => rw [hp, inner_sub_right]
    _ ≤ |⟪v, z-y⟫_ℝ| + |⟪v, old-y⟫_ℝ| := abs_sub _ _
    _ ≤ c*(‖z-y‖^2 + ‖old-y‖^2) := by linarith only [hnew, hold]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff hc

/-- Scalar absorption of the smooth, metric, normal-chord, batch and reset terms.
Here `c` bounds the previous normal times its chord constant and `j` is the
endpoint projection's normal coefficient, both expressed in force units. -/
theorem client_absorption {σ x L c j b d p r E S drop : ℝ}
    (hs : 0 < σ) (hx : 0 ≤ x) (hx3 : x ≤ 1/3) (hL : L ≤ σ/8)
    (hj : 0 ≤ j) (hgeo : 2*c+j ≤ σ/8)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hE : 0 ≤ E) (hS : d^2 ≤ S)
    (hR : r^2 ≤ ((33:ℝ)/32)^2 * E * S)
    (hdrop : (σ-L)/2*p^2 - ((b+2*L*d)*p + σ/8*d*p +
      c*(2*p^2+12*d^2) + j*p^2 + σ*x*r*p) ≤ drop) :
    σ/8*p^2 - 8*b^2/σ - (2*E+2)*(σ*(1+x))*S ≤
      drop - σ*(1+3*x/2)*r^2 := by
  have hbp : b*p - σ/32*p^2 ≤ 8*b^2/σ := by
    apply (le_div_iff₀ hs).mpr
    nlinarith only [sq_nonneg (σ*p-16*b)]
  have hdp := mul_le_mul_of_nonneg_right hL (mul_nonneg hd hp)
  have hyD : 3*σ/8*d*p ≤ 3*σ/32*p^2 + 3*σ/8*d^2 := by
    nlinarith only [mul_nonneg hs.le (sq_nonneg (p-2*d))]
  have hyR : σ*x*r*p ≤ σ/16*p^2 + 4*σ*x^2*r^2 := by
    nlinarith only [mul_nonneg hs.le (sq_nonneg (p-8*x*r))]
  have hnP := mul_le_mul_of_nonneg_right hgeo (sq_nonneg p)
  have hnD := mul_le_mul_of_nonneg_right (show 12*c ≤ 3*σ/4 by linarith) (sq_nonneg d)
  have hlp := mul_le_mul_of_nonneg_right hL (sq_nonneg p)
  have hds : 9*σ/8*d^2 ≤ 2*(σ*(1+x))*S := by
    have hS0 := (sq_nonneg d).trans hS
    have hsx := mul_nonneg hs.le hx
    nlinarith only [mul_le_mul_of_nonneg_left hS hs.le, mul_nonneg hs.le hS0,
      mul_nonneg hsx hS0]
  have hcoef := MoreauBudget.reset_coefficient hx hx3
  have hS0 := (sq_nonneg d).trans hS
  have hcoefS := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (mul_nonneg hs.le hE) hS0)
  have hpay : σ*(1+3*x/2+4*x^2)*r^2 ≤ 2*(1+x)*σ*E*S := by
    calc
      _ ≤ σ*(1+3*x/2+4*x^2)*(((33:ℝ)/32)^2*E*S) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ ≤ _ := by linarith only [hcoefS]
  linarith only [hbp, hdrop, hdp, hyD, hyR, hnP, hnD, hlp, hds, hpay]

/-- The tangent equation supplies the virtual normal at the last local base;
inserting the full projected step gives the force used in the endpoint expansion. -/
theorem last_force_identity (g sample π s y z d h v n : V) {σ τ x : ℝ}
    (hn : n = sample + (π + τ • (y-s)) + τ • d + v)
    (hz : z = y + d + h) (hτ : τ = σ*(1+x)) :
    g + π + σ • (z-s) =
      (g-sample) - v + n + τ • h - (σ*x) • (z-s) := by
  rw [hn, hz, hτ]
  module

omit [InnerProductSpace ℝ V] in
/-- Same-point finite-batch discrepancy and smooth variation across the last chord. -/
theorem mismatch_bound (gNext gBase sample : V) {dist d L b : ℝ} (hL : 0 ≤ L)
    (hLip : ‖gNext-gBase‖ ≤ L*dist) (hbatch : ‖gBase-sample‖ ≤ b)
    (hmove : dist ≤ 2*d) : ‖gNext-sample‖ ≤ b+2*L*d := by
  have htri := norm_add_le (gNext-gBase) (gBase-sample)
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hLip, hbatch, mul_le_mul_of_nonneg_left hmove hL]

/-- The manuscript's geometry-radius condition and penalty ratio pay for both normals. -/
theorem normal_budget_of_ratio {σ τ a Cn Cp : ℝ} (hs : 0 ≤ σ)
    (ha : 0 ≤ a) (hN : 0 ≤ Cn) (hP : 0 ≤ Cp) (hratio : τ ≤ 4/3*σ)
    (hrad : (4/3)*Cn*(2*a+Cp*a^2) ≤ 1/8) :
    2*(Cn*a*τ) + τ*Cn*Cp*a^2 ≤ σ/8 := by
  have hτ := mul_le_mul_of_nonneg_right hratio
    (show 0 ≤ Cn*(2*a+Cp*a^2) by positivity)
  nlinarith only [hτ, mul_le_mul_of_nonneg_left hrad hs]

/-- One honest endpoint together with the last-step force decomposition. -/
structure EpochData (V : Type*) where
  F : V → ℝ
  point : ℕ → V
  direction : ℕ → V
  previous : V
  multiplier : V
  grad : V
  mismatch : V
  metric : V
  normal : V
  projection : V
  batchBound : ℝ
  normalCoeff : ℝ
  projectionCoeff : ℝ

variable (c : EpochData V)

def EpochData.endShift (E : ℕ) := c.point E - c.previous
def EpochData.consensus (E : ℕ) := c.point E - c.point 0
def EpochData.stepEnergy (E : ℕ) : ℝ := ∑ k ∈ Finset.range E, ‖c.direction k‖^2
def EpochData.updated (E : ℕ) (τ : ℝ) := c.multiplier + τ • c.consensus E

/-- Primitive analytic and algorithmic inputs at the last local step.
The two previous-base chord estimates are separate; their sum is proved above. -/
structure EpochData.Valid (E : ℕ) (σ x L : ℝ) : Prop where
  smooth : -⟪c.grad, c.endShift E⟫_ℝ - L/2*‖c.endShift E‖^2 ≤
    c.F c.previous - c.F (c.point E)
  movement : ∀ k < E, ‖c.point (k+1) - c.point k‖ ≤ 33/32*‖c.direction k‖
  force : c.grad + c.multiplier + σ • c.consensus E =
    c.mismatch - c.metric + c.normal + c.projection - (σ*x) • c.consensus E
  sampleNorm : ‖c.mismatch‖ ≤ c.batchBound + 2*L*‖c.direction (E-1)‖
  metricNorm : ‖c.metric‖ ≤ σ/8*‖c.direction (E-1)‖
  previousChord : |⟪c.normal, c.previous - c.point (E-1)⟫_ℝ| ≤
    c.normalCoeff * ‖c.previous - c.point (E-1)‖^2
  lastChord : |⟪c.normal, c.point E - c.point (E-1)⟫_ℝ| ≤
    c.normalCoeff * ‖c.point E - c.point (E-1)‖^2
  endpointChord : |⟪c.projection, c.endShift E⟫_ℝ| ≤
    c.projectionCoeff * ‖c.endShift E‖^2
  normalNonneg : 0 ≤ c.normalCoeff
  projNonneg : 0 ≤ c.projectionCoeff
  normalBudget : 2*c.normalCoeff + c.projectionCoeff ≤ σ/8

/-- A complete client contribution, including the terminal multiplier update.
The norm of the consensus residual and the last direction are derived from
the actual sequence of local points and directions. -/
theorem EpochData.client_reset {E : ℕ} (hE : 0 < E) {σ x L : ℝ}
    (hs : 0 < σ) (hx : 0 ≤ x) (hx3 : x ≤ 1/3) (hL : L ≤ σ/8)
    (v : c.Valid E σ x L) :
    σ/8*‖c.endShift E‖^2 - 8*c.batchBound^2/σ -
      (2*(E:ℝ)+2)*(σ*(1+x))*c.stepEnergy E ≤
        anchored c.F (c.point 0) c.multiplier σ c.previous -
        anchored c.F (c.point 0) (c.updated E (σ*(1+x))) (σ*(1+x)) (c.point E) := by
  have hk : E-1 < E := by omega
  have he : E-1+1 = E := by omega
  have hstep := v.movement (E-1) hk
  rw [he] at hstep
  have hmove : ‖c.point E - c.point (E-1)‖ ≤ 2*‖c.direction (E-1)‖ := by
    linarith only [hstep, norm_nonneg (c.direction (E-1))]
  have hn := two_chords c.normal c.previous (c.point (E-1)) (c.point E)
    v.normalNonneg (norm_nonneg _) hmove v.previousChord v.lastChord
  have hgrad := (abs_real_inner_le_norm c.mismatch (c.endShift E)).trans
    (mul_le_mul_of_nonneg_right v.sampleNorm (norm_nonneg _))
  have hmetric := (abs_real_inner_le_norm c.metric (c.endShift E)).trans
    (mul_le_mul_of_nonneg_right v.metricNorm (norm_nonneg _))
  have hR := abs_real_inner_le_norm (c.consensus E) (c.endShift E)
  have hn' : |⟪c.normal, c.endShift E⟫_ℝ| ≤
      c.normalCoeff*(2*‖c.endShift E‖^2+12*‖c.direction (E-1)‖^2) := hn
  have hforce : ⟪c.grad+c.multiplier+σ • c.consensus E, c.endShift E⟫_ℝ ≤
      (c.batchBound+2*L*‖c.direction (E-1)‖)*‖c.endShift E‖ +
      σ/8*‖c.direction (E-1)‖*‖c.endShift E‖ +
      c.normalCoeff*(2*‖c.endShift E‖^2+12*‖c.direction (E-1)‖^2) +
      c.projectionCoeff*‖c.endShift E‖^2 + σ*x*‖c.consensus E‖*‖c.endShift E‖ := by
    rw [v.force]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    have hneg := mul_le_mul_of_nonneg_left (abs_le.mp hR).1 (mul_nonneg hs.le hx)
    linarith only [(le_abs_self _).trans hgrad, (abs_le.mp hmetric).1,
      (le_abs_self _).trans hn', (le_abs_self _).trans v.endpointChord, hneg]
  have hexp := reverse_block (σ := σ) c.F (c.point 0) c.multiplier c.previous
    (c.point E) c.grad v.smooth
  change (σ-L)/2*‖c.endShift E‖^2 - ⟪_, c.endShift E⟫_ℝ ≤ _ at hexp
  have hS : ‖c.direction (E-1)‖^2 ≤ c.stepEnergy E :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖c.direction k‖) (Finset.mem_range.mpr hk)
  have hres := MoreauBudget.epoch_displacement c.point c.direction E v.movement
  have hblock := client_absorption hs hx hx3 hL v.projNonneg v.normalBudget
    (norm_nonneg (c.direction (E-1))) (norm_nonneg (c.endShift E)) (Nat.cast_nonneg E)
    hS (show ‖c.consensus E‖^2 ≤ (33/32:ℝ)^2*(E:ℝ)*c.stepEnergy E from hres)
    ((sub_le_sub_left hforce _).trans hexp)
  have hfee := dual_penalty_identity c.F (c.point 0) c.multiplier (c.point E) σ (σ*(1+x))
  change anchored _ _ (c.updated E _) _ _ = _ + _*‖c.consensus E‖^2 at hfee
  linarith only [hblock, hfee]

/-- Honest weighted sum of the raw client bounds and the server block change.
Multipliers on the new state are computed from each actual endpoint. -/
theorem honest_round_raw {ι : Type*} (I : Finset ι) (weight : ι → ℝ)
    (data : ι → EpochData V) {E : ℕ} (hE : 0 < E) {σ x L : ℝ}
    (hs : 0 < σ) (hx : 0 ≤ x) (hx3 : x ≤ 1/3) (hL : L ≤ σ/8)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (valid : ∀ i ∈ I, (data i).Valid E σ x L)
    {before after serverDrop : ℝ}
    (hledger : before-after = serverDrop + ∑ i ∈ I, weight i *
      (anchored (data i).F ((data i).point 0) (data i).multiplier σ (data i).previous -
        anchored (data i).F ((data i).point 0) ((data i).updated E (σ*(1+x)))
          (σ*(1+x)) ((data i).point E))) :
    serverDrop + σ/8*(∑ i ∈ I, weight i * ‖(data i).endShift E‖^2)
      - 8/σ*(∑ i ∈ I, weight i * (data i).batchBound^2)
      - (2*(E:ℝ)+2)*(σ*(1+x))*(∑ i ∈ I, weight i * (data i).stepEnergy E)
      ≤ before-after := by
  have hsum := Finset.sum_le_sum (s := I) (fun i hi =>
    mul_le_mul_of_nonneg_left ((data i).client_reset hE hs hx hx3 hL (valid i hi)) (hw i hi))
  have hrearr :
      σ/8*(∑ i ∈ I, weight i * ‖(data i).endShift E‖^2)
        - 8/σ*(∑ i ∈ I, weight i * (data i).batchBound^2)
        - (2*(E:ℝ)+2)*(σ*(1+x))*(∑ i ∈ I, weight i * (data i).stepEnergy E)
        = ∑ i ∈ I, weight i *
          (σ/8*‖(data i).endShift E‖^2 - 8*(data i).batchBound^2/σ -
            (2*(E:ℝ)+2)*(σ*(1+x))*(data i).stepEnergy E) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  linarith only [hsum, hrearr, hledger]

end Convergence.EndpointResetBound
