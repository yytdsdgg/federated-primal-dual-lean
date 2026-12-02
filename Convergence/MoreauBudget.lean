import Convergence.PenaltyGrowth
import Convergence.MoreauBounds

/-! Finite-horizon scalar bookkeeping in the Moreau error-floor theorem. Index zero
corresponds to the first charged round after initialization. The input inequalities
are the paper's per-round geometric and sampling bounds. -/

open scoped BigOperators

namespace Convergence.MoreauBudget

/-- Combine the honest block change, adjacent-step estimate and tangent dispersion estimate.
    The local step energies `oldSteps` and `newSteps` include their respective penalties;
    `batch` and `population` are the squared batch and combined population errors divided by the
    previous penalty. Here `robustFee` is κθ/ν and `curvature` is νβ. -/
theorem one_round_lyapunov
    {steps lagrangianOld lagrangianNew oldSteps newSteps serverStepSq endpointDrop
      serverDrop dispersion batch population curvature drift robustFee : ℝ}
    (hE : 0 ≤ steps) (hOld : 0 ≤ oldSteps) (hp : 0 ≤ serverStepSq) (hFee : 0 ≤ robustFee)
    (hraw : serverDrop + endpointDrop - 8 * batch - (2 * steps + 2) * newSteps ≤
      lagrangianOld - lagrangianNew)
    (hadj : newSteps ≤ 3 / 4 * oldSteps + drift * serverStepSq + 12 * steps * batch)
    (hserver : curvature / 2 * serverStepSq - robustFee * dispersion ≤ serverDrop)
    (hdisp : dispersion ≤ 3 * population + 27 * steps * oldSteps)
    (hdamp : 27 * steps * robustFee ≤ 1) (hdrift : (8 * steps + 16) * drift ≤ curvature / 4) :
    curvature / 4 * serverStepSq + endpointDrop + newSteps ≤
      (lagrangianOld + (6 * steps + 13) * oldSteps) -
      (lagrangianNew + (6 * steps + 13) * newSteps) +
      (8 + 12 * (8 * steps + 16) * steps) * batch + 3 * robustFee * population := by
  have hpay := mul_le_mul_of_nonneg_left hadj (by positivity : 0 ≤ 8 * steps + 16)
  nlinarith only [hraw, hserver, hpay, mul_le_mul_of_nonneg_left hdisp hFee,
    mul_le_mul_of_nonneg_right hdamp hOld, mul_le_mul_of_nonneg_right hdrift hp]

/-- Square the five contributions at the broadcast, insert the honest tangent dispersion bound,
    and charge each term to the round drop, the preceding local steps, or the error floor.
    Here `endpointSq` denotes the weighted mean of squared endpoint differences. -/
theorem broadcast_residual_budget
    {grad p β σ σNext q ν κ E C variance endpointSq oldSteps newSteps ω ζ : ℝ}
    (hgrad : 0 ≤ grad) (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hNext : σ ≤ σNext) (hq : 0 ≤ q)
    (hκ : 0 ≤ κ) (hE : 0 ≤ E) (hV : 0 ≤ variance) (hEnd : 0 ≤ endpointSq)
    (hOld : 0 ≤ oldSteps) (hNew : 0 ≤ newSteps)
    (hqβ : q * β = 1) (hθ : q * σ ≤ 1) (hdamp : 27 * E * κ * (q * σ) ≤ ν)
    (hC₁ : 320 ≤ C * ν) (hC₂ : 40 ≤ C) (hC₃ : 80 * E ≤ C)
    (hdisp : σ ^ 2 * variance ≤ 3 * (ζ ^ 2 + ω ^ 2) + 27 * E * σ ^ 2 * oldSteps)
    (hbound : grad ≤ 4 * β * p + σ * √(κ * variance) + σ * √endpointSq +
      4 * σ * √(E * newSteps) + ω) :
    q * grad ^ 2 ≤
      C * (ν * β / 4 * p ^ 2 + σ / 8 * endpointSq + σNext * newSteps) +
      5 * ν * σ * oldSteps + q * (5 * ω ^ 2 + 15 * κ * (ζ ^ 2 + ω ^ 2)) := by
  have cs (a b c d e : ℝ) :
      (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
    let x : Fin 5 → ℝ := ![a, b, c, d, e]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 5 => (1 : ℝ)) x
    simpa [x, Fin.sum_univ_succ, add_assoc] using h
  have hsq := (sq_le_sq₀ hgrad (hgrad.trans hbound)).mpr hbound
  have hh := mul_le_mul_of_nonneg_left
    (hsq.trans (cs _ _ _ _ _)) hq
  rw [mul_pow σ, Real.sq_sqrt (mul_nonneg hκ hV), mul_pow σ, Real.sq_sqrt hEnd,
    mul_pow (4 * σ), Real.sq_sqrt (mul_nonneg hE hNew)] at hh
  have hserver : 5 * q * (4 * β * p) ^ 2 ≤ C * (ν * β / 4 * p ^ 2) := by
    have heq := congrArg (fun t : ℝ => t * β * p ^ 2) hqβ
    dsimp only at heq
    nlinarith only [heq, mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hβ (sq_nonneg p))]
  have hscale := mul_le_mul_of_nonneg_right hθ hσ
  have hEndpoint : 5 * q * σ ^ 2 * endpointSq ≤ C * (σ / 8 * endpointSq) := by
    nlinarith only [mul_le_mul_of_nonneg_right hscale hEnd,
      mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hσ hEnd)]
  have hLocal : 5 * q * (4 * σ) ^ 2 * (E * newSteps) ≤ C * (σNext * newSteps) := by
    nlinarith only [mul_le_mul_of_nonneg_right hscale (mul_nonneg hE hNew),
      mul_le_mul_of_nonneg_right hC₃ (mul_nonneg hσ hNew),
      mul_le_mul_of_nonneg_right hNext (mul_nonneg (by linarith only [hC₂]) hNew)]
  have hRobust : 5 * q * σ ^ 2 * (κ * variance) ≤
      15 * q * κ * (ζ ^ 2 + ω ^ 2) + 5 * ν * σ * oldSteps := by
    nlinarith only [mul_le_mul_of_nonneg_left hdisp (mul_nonneg hq hκ),
      mul_le_mul_of_nonneg_right hdamp (mul_nonneg hσ hOld)]
  linarith only [hh, hserver, hEndpoint, hLocal, hRobust]

/-- Accumulating the round decreases with a one-round delay leaves a single
    warm-up payment. The multiplier of the final drop is retained on the left. -/
theorem weighted_lagged_descent
    (energy drop weight grad : ℕ → ℝ) {C lag roundFloor oracleFloor : ℝ}
    (hC : 0 ≤ C) (hLag : 0 ≤ lag)
    (hdescent : ∀ j, drop (j + 1) ≤ energy j - energy (j + 1) + weight j * roundFloor)
    (hbridge : ∀ j, weight j * grad j ^ 2 ≤
      C * drop (j + 1) + lag * drop j + weight j * oracleFloor) (n : ℕ) :
    (∑ j ∈ Finset.range n, weight j * grad j ^ 2) + lag * drop n ≤
      (C + lag) * (energy 0 - energy n) + lag * drop 0 +
        (∑ j ∈ Finset.range n, weight j) * ((C + lag) * roundFloor + oracleFloor) := by
  induction n with
  | zero => simp
  | succ j ih =>
    simp only [Finset.sum_range_succ]
    have hpay := mul_le_mul_of_nonneg_left (hdescent j) (add_nonneg hC hLag)
    nlinarith only [ih, hbridge j, hpay]

/-- A finite weighted mean of the original residual. Each geometric smooth-residual
    bound has been charged through the previous lemma; the nonsmooth support defect
    is transferred per point before normalization. -/
theorem original_weighted_mean
    (energy drop weight grad residual : ℕ → ℝ) (n : ℕ)
    {C lag roundFloor oracleFloor gap energyLower : ℝ} (hC : 0 ≤ C) (hLag : 0 ≤ lag)
    (hdescent : ∀ j, drop (j + 1) ≤ energy j - energy (j + 1) + weight j * roundFloor)
    (hbridge : ∀ j, weight j * grad j ^ 2 ≤
      C * drop (j + 1) + lag * drop j + weight j * oracleFloor)
    (hsupport : ∀ j, residual j ^ 2 ≤ grad j * residual j + gap)
    (hweight : ∀ j, 0 ≤ weight j) (hdrop : 0 ≤ drop n) (hlower : energyLower ≤ energy n)
    (hmass : 0 < ∑ j ∈ Finset.range n, weight j) :
    (∑ j ∈ Finset.range n, weight j * residual j ^ 2) / (∑ j ∈ Finset.range n, weight j) ≤
      ((C + lag) * (energy 0 - energyLower) + lag * drop 0) /
        (∑ j ∈ Finset.range n, weight j) + ((C + lag) * roundFloor + oracleFloor + 2 * gap) := by
  have hpoint (j : ℕ) : weight j * residual j ^ 2 ≤
      weight j * grad j ^ 2 + weight j * (2 * gap) := by
    have hsq : residual j ^ 2 ≤ grad j ^ 2 + 2 * gap := by
      nlinarith only [hsupport j, sq_nonneg (grad j - residual j)]
    simpa [mul_add] using mul_le_mul_of_nonneg_left hsq (hweight j)
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hpoint j)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have ht := weighted_lagged_descent energy drop weight grad hC hLag hdescent hbridge n
  have hel := mul_le_mul_of_nonneg_left hlower (add_nonneg hC hLag)
  have hlast := mul_nonneg hLag hdrop
  apply (div_le_iff₀ hmass).mpr
  rw [add_mul, div_mul_cancel₀ _ hmass.ne']
  nlinarith only [hsum, ht, hel, hlast]

/-- The actual penalty recurrence and a positive damping lower bound imply the
    square-root growth of the weights of rounds 1 through n. -/
theorem penalty_weight_mass (v theta : ℕ → ℝ) {delta damping : ℝ} (n : ℕ)
    (hn : 0 < n) (hd : 0 < delta) (hv0 : 0 < v 0) (ha : 0 < damping)
    (hstep : ∀ j, v (j + 1) = v j + delta / v j) (htheta : ∀ j, damping ≤ theta j) :
    damping * Real.sqrt n / Real.sqrt (v 0 ^ 2 + 2 * delta + delta ^ 2 / v 0 ^ 2) ≤
      ∑ j ∈ Finset.range n, theta (j + 1) / v (j + 1) := by
  let growth := 2 * delta + delta ^ 2 / v 0 ^ 2
  let cap := Real.sqrt (v 0 ^ 2 + growth)
  have hgr : 0 ≤ growth := by dsimp [growth]; positivity
  have hcap : 0 < cap := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hv0) hgr)
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hv (k : ℕ) : 0 < v k := by
    induction k with
    | zero => exact hv0
    | succ j ih => rw [hstep]; exact add_pos ih (div_pos hd ih)
  have hu (k : ℕ) (hk : k < n) : v (k + 1) ≤ cap * Real.sqrt n := by
    have hu0 := (Convergence.PenaltyGrowth.squared_growth v hd hv0 hstep (k + 1)).2
    change v (k + 1) ^ 2 ≤ v 0 ^ 2 + ((k + 1 : ℕ) : ℝ) * growth at hu0
    have hkreal : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    have hupper : v (k + 1) ^ 2 ≤ (v 0 ^ 2 + growth) * n := by
      nlinarith only [hu0, mul_le_mul_of_nonneg_right hkreal hgr,
        mul_le_mul_of_nonneg_right hnreal (sq_nonneg (v 0))]
    apply (sq_le_sq₀ (hv _).le (mul_pos hcap hs).le).mp
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    simpa [cap, Real.sq_sqrt (add_nonneg (sq_nonneg (v 0)) hgr)] using hupper
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      damping / (cap * Real.sqrt n) ≤ theta (k + 1) / v (k + 1) := by
    exact (div_le_div_of_nonneg_left ha.le (hv _) (hu k (Finset.mem_range.mp hk))).trans
      (div_le_div_of_nonneg_right (htheta _) (hv _).le)
  calc
    damping * Real.sqrt n / Real.sqrt (v 0 ^ 2 + 2 * delta + delta ^ 2 / v 0 ^ 2)
        = (n : ℝ) * (damping / (cap * Real.sqrt n)) := by
          rw [add_assoc (v 0 ^ 2) (2 * delta)]
          change damping * Real.sqrt n / cap = _
          field_simp [hcap.ne', hs.ne']
          have hsquare := congrArg (fun z : ℝ => damping * cap * z)
            (Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)))
          dsimp only at hsquare
          linarith only [hsquare]
    _ = ∑ _j ∈ Finset.range n, damping / (cap * Real.sqrt n) := by simp
    _ ≤ _ := Finset.sum_le_sum hterm

/-- Invert a mean-square residual bound using the integer communication budget.
    Here n is the number of sampled rounds after the initial warm-up broadcast. -/
theorem target_from_ceiling {bound trans floor eps : ℝ} (n : ℕ)
    (hn : 0 < n) (hc : 0 ≤ trans) (he : 0 < eps)
    (hbudget : ⌈(trans / eps ^ 2) ^ 2⌉₊ ≤ n)
    (hbound : bound ≤ trans / Real.sqrt n + floor) : bound ≤ floor + eps ^ 2 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < eps ^ 2 := sq_pos_of_pos he
  have hsq : (trans / eps ^ 2) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hbudget)
  rw [← Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))] at hsq
  have hr := (sq_le_sq₀ (div_nonneg hc hd.le) hs.le).mp hsq
  have htarget : trans / Real.sqrt n ≤ eps ^ 2 := by
    apply (div_le_iff₀ hs).mpr
    simpa [mul_comm] using (div_le_iff₀ hd).mp hr
  linarith

/-- Square the projected displacements over an epoch. The indexing is by the actual
    successive client points; the differences telescope before Cauchy--Schwarz. -/
theorem epoch_displacement {V : Type*} [NormedAddCommGroup V] (y d : ℕ → V)
    (k : ℕ) {t : ℝ}
    (hstep : ∀ j < k, ‖y (j + 1) - y j‖ ≤ t * ‖d j‖) :
    ‖y k - y 0‖ ^ 2 ≤ t ^ 2 * k * ∑ j ∈ Finset.range k, ‖d j‖ ^ 2 := by
  have htri : ‖y k - y 0‖ ≤ ∑ j ∈ Finset.range k, ‖y (j + 1) - y j‖ := by
    clear hstep
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ← sub_add_sub_cancel (y (j + 1)) (y j) (y 0)]
      exact (norm_add_le _ _).trans (by linarith)
  have hs := Finset.sum_le_sum (s := Finset.range k)
    (fun j hj => hstep j (Finset.mem_range.mp hj))
  rw [← Finset.mul_sum] at hs
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (htri.trans hs))).mpr
    (htri.trans hs)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun _ : ℕ => (1 : ℝ)) (fun j => ‖d j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  rw [mul_pow] at hsq
  exact hsq.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcs (sq_nonneg t))

/-- Bound the penalty-update, reset and Young coefficients in units of the new penalty.
    The dimensionless increment x is delta / sigma². -/
theorem reset_coefficient {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/3) :
    (1 + 3*x/2 + 4*x^2) * ((33:ℝ)/32)^2 ≤ 2*(1+x) := by
  nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]

/-- Square and sum the per-step comparison. The broadcast drift is charged only on step zero. -/
theorem adjacent_epoch_squares (step prev : ℕ → ℝ) (E : ℕ) (b p r : ℝ)
    (hpos : ∀ k < E, 0 ≤ step k)
    (hstep : ∀ k < E, step k ≤ prev k / 4 + b + if k = 0 then p+r else 0) :
    (∑ k ∈ Finset.range E, (step k)^2) ≤
    (∑ k ∈ Finset.range E, (prev k)^2)/3 + 8*E*b^2 + 8*p^2 + 8*r^2 := by
  have hpoint (k : ℕ) (hk : k ∈ Finset.range E) :
      (step k)^2 ≤ (prev k)^2 / 3 + 8*b^2 + if k = 0 then 8*p^2+8*r^2 else 0 := by
    have hp := hpos k (Finset.mem_range.mp hk)
    have hu := hstep k (Finset.mem_range.mp hk)
    have hsq := (sq_le_sq₀ hp (hp.trans hu)).mpr hu
    by_cases hz : k = 0
    · simp only [if_pos hz] at hsq ⊢
      have hfour (a b c d : ℝ) : (a+b+(c+d))^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
        nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
          sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
      nlinarith [hfour (prev k/4) b p r, sq_nonneg (prev k), sq_nonneg b,
        sq_nonneg p, sq_nonneg r]
    · simp only [if_neg hz, add_zero] at hsq ⊢
      nlinarith [sq_nonneg (prev k/4 - b), sq_nonneg (prev k), sq_nonneg b]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_range] at hsum
  split_ifs at hsum <;> nlinarith only [hsum, sq_nonneg p, sq_nonneg r]

/-- Absorb the current epoch into its left hand side and convert the preceding
    energy to the old penalty before averaging over honest clients. -/
theorem adjacent_epoch_payment {next old newSteps oldSteps drift batch E χ : ℝ}
    (hs : 0 ≤ next) (hOld : 0 ≤ oldSteps) (hRatio : next ≤ 4/3*old)
    (hχ : (3/2)*(1/3+32*E*χ^2) ≤ 9/16)
    (hlocal : newSteps ≤ (newSteps+oldSteps)/3 + 8*E*batch +
      8*χ^2*drift + 32*E*χ^2*oldSteps) :
    next*newSteps ≤ 3/4*old*oldSteps + 12*χ^2*next*drift + 12*E*next*batch := by
  have hcoef := mul_le_mul_of_nonneg_right hχ hOld
  have hfirst : newSteps ≤ 9/16*oldSteps + 12*E*batch+12*χ^2*drift := by
    nlinarith only [hlocal,hcoef]
  nlinarith only [mul_le_mul_of_nonneg_left hfirst hs, mul_le_mul_of_nonneg_right hRatio hOld]

/-- Public weight of the first n charged rounds, using the average squared penalty. -/
theorem sharp_penalty_weight_mass (v theta : ℕ → ℝ) {delta damping : ℝ} (n : ℕ)
    (hd : 0 < delta) (hv0 : 0 < v 0) (ha : 0 < damping)
    (hstep : ∀ j, v (j + 1) = v j + delta / v j) (htheta : ∀ j, damping ≤ theta j) :
    damping * n / Real.sqrt (v 0 ^ 2 + (n + 1) * (2 * delta + delta ^ 2 / v 0 ^ 2) / 2) ≤
      ∑ j ∈ Finset.range n, theta (j + 1) / v (j + 1) := by
  let c := 2 * delta + delta ^ 2 / v 0 ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let s := Real.sqrt (v 0 ^ 2 + (n + 1) * c / 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ^ 2 = v 0 ^ 2 + (n + 1) * c / 2 := Real.sq_sqrt (by positivity)
  have hv (k : ℕ) : 0 < v k := by
    induction k with
    | zero => exact hv0
    | succ j ih => rw [hstep]; exact add_pos ih (div_pos hd ih)
  have hsums (k : ℕ) : (∑ j ∈ Finset.range k, v (j + 1) ^ 2) ≤
      k * (v 0 ^ 2 + (k + 1) * c / 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hg := (Convergence.PenaltyGrowth.squared_growth v hd hv0 hstep (k + 1)).2
      change v (k + 1) ^ 2 ≤ v 0 ^ 2 + ((k + 1 : ℕ) : ℝ) * c at hg
      rw [Finset.sum_range_succ, Nat.cast_succ]
      rw [Nat.cast_succ] at hg
      exact (add_le_add ih hg).trans_eq (by ring)
  -- The tangent lower bound for 1/sqrt in squared-penalty units.
  have ht (j : ℕ) : 3 * s ^ 2 - v (j + 1) ^ 2 ≤ (2 * s ^ 3) / v (j + 1) := by
    apply (le_div_iff₀ (hv _)).mpr
    nlinarith only [mul_nonneg (sq_nonneg (v (j + 1) - s)) (by linarith [hv (j + 1)] :
      0 ≤ v (j + 1) + 2 * s)]
  have hterm (j : ℕ) :
      damping * (3 * s ^ 2 - v (j + 1) ^ 2) ≤ 2 * s ^ 3 * (theta (j + 1) / v (j + 1)) := by
    calc
      _ ≤ damping * (2 * s ^ 3 / v (j + 1)) := mul_le_mul_of_nonneg_left (ht j) ha.le
      _ = 2 * s ^ 3 * (damping / v (j + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (htheta _) (hv _).le)
        (by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hterm j)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hscaled := mul_le_mul_of_nonneg_left (hsums n) ha.le
  rw [← hs2] at hscaled
  change damping * n / s ≤ _
  apply (div_le_iff₀ hs).mpr
  apply le_of_mul_le_mul_left (a := 2 * s ^ 2) _ (by positivity)
  linarith only [hsum, hscaled]

/-- Finite-horizon estimate for the retracted residual, composing the pointwise
    Moreau bridge, the lagged energy budget, and the actual penalty recurrence. -/
theorem sharp_retracted_budget
    (energy drop grad residual penalty theta : ℕ → ℝ) (n : ℕ)
    {delta damping C lag roundFloor gradFloor bias lower P : ℝ}
    (hn : 0 < n) (hd : 0 < delta) (hv : 0 < penalty 0) (ha : 0 < damping)
    (hrec : ∀ j, penalty (j+1) = penalty j + delta / penalty j)
    (hθ : ∀ j, damping ≤ theta j)
    (hC : 0 ≤ C) (hLag : 0 ≤ lag) (hlast : 0 ≤ drop n) (hlower : lower ≤ energy n)
    (hP : 0 ≤ P) (hinit : (C+lag)*(energy 0 - lower) + lag*drop 0 ≤ P)
    (hdescent : ∀ j, drop (j+1) ≤ energy j - energy (j+1) +
      (theta (j+1)/penalty (j+1))*roundFloor)
    (hbridge : ∀ j, (theta (j+1)/penalty (j+1)) * grad j ^ 2 ≤
      C * drop (j+1) + lag * drop j + (theta (j+1)/penalty (j+1))*gradFloor)
    (hretract : ∀ j, residual j ^ 2 ≤ 4 * grad j ^ 2 + bias) :
    let q := fun j => theta (j+1)/penalty (j+1)
    (∑ j ∈ Finset.range n, q j * residual j ^ 2) / (∑ j ∈ Finset.range n, q j) ≤
      4*P*Real.sqrt (penalty 0 ^ 2 + (n+1) * (2*delta + delta^2/penalty 0^2) / 2) /
        (damping*n) + 4*((C+lag)*roundFloor+gradFloor)+bias := by
  intro q
  let cap := Real.sqrt (penalty 0 ^ 2 + (n+1) * (2*delta + delta^2/penalty 0^2) / 2)
  let mass := ∑ j ∈ Finset.range n, q j
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hvpos (k : ℕ) : 0 < penalty k := by
    induction k with
    | zero => exact hv
    | succ j ih => rw [hrec]; exact add_pos ih (div_pos hd ih)
  have hq (j : ℕ) : 0 ≤ q j := (div_pos (ha.trans_le (hθ _)) (hvpos _)).le
  have hmass : damping*n / cap ≤ mass := sharp_penalty_weight_mass _ _ n hd hv ha hrec hθ
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hdampN := mul_pos ha hnR
  have hm : 0 < mass := (div_pos hdampN hcap).trans_le hmass
  have hsum := weighted_lagged_descent energy drop q grad hC hLag hdescent hbridge n
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun j _ =>
    mul_le_mul_of_nonneg_left (hretract j) (hq j))
  have hexp : (∑ j ∈ Finset.range n, q j * (4 * grad j ^ 2 + bias)) =
      4 * (∑ j ∈ Finset.range n, q j * grad j ^ 2) + mass * bias := by
    simp only [mass, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hexp] at hs
  change _ + _ ≤ _ + mass * _ at hsum
  have hmean : (∑ j ∈ Finset.range n, q j * residual j ^ 2) / mass ≤
      4*P/mass + 4*((C+lag)*roundFloor + gradFloor)+bias := by
    apply (div_le_iff₀ hm).mpr
    rw [add_mul, add_mul, div_mul_cancel₀ _ hm.ne']
    nlinarith only [hs, hsum, hinit, mul_nonneg hLag hlast,
      mul_le_mul_of_nonneg_left hlower (add_nonneg hC hLag)]
  have hinv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*P)
    (div_pos hdampN hcap) hmass
  rw [div_div_eq_mul_div] at hinv
  exact hmean.trans (by dsimp only [cap] at hinv; linarith only [hinv])

/-- Explicit inversion of the two-scale bound at a target strictly above its floor. -/
theorem sharp_target {s c n H : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hn : 0 < n) (hbudget : c*H^2+s*H ≤ n) :
    H * Real.sqrt (s^2+c*n) / n ≤ 1 := by
  have hsn : H*s ≤ n := by nlinarith [mul_nonneg (sq_nonneg H) hc]
  have hprod : (H*s)*(H*s) ≤ n*(n-H^2*c) :=
    mul_le_mul hsn (by linarith) (mul_nonneg hH hs) hn.le
  apply (div_le_iff₀ hn).mpr
  rw [one_mul]
  apply (sq_le_sq₀ (mul_nonneg hH (Real.sqrt_nonneg _)) hn.le).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hc hn.le))]
  nlinarith only [hprod]

/-- Uniform finite epsilon bound: H and the initial penalty both grow at most as
    epsilon⁻², so their product and H² cost at most a multiple of epsilon⁻⁴. -/
theorem fourth_power_budget {eps s c H S U n : ℝ}
    (he : 0 < eps) (hs : 0 ≤ s) (hc : 0 ≤ c) (hH : 0 ≤ H) (hn : 0 < n)
    (hsCap : s ≤ S/eps^2) (hHCap : H ≤ U/eps^2)
    (hbudget : (c*U^2+S*U)/eps^4 ≤ n) :
    H * Real.sqrt (s^2+c*n) / n ≤ 1 := by
  apply sharp_target hs hc hH hn
  have hsq := (sq_le_sq₀ hH (hH.trans hHCap)).mpr hHCap
  have hprod := mul_le_mul hsCap hHCap hH (hs.trans hsCap)
  calc
    c*H^2+s*H ≤ c*(U/eps^2)^2+(S/eps^2)*(U/eps^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq hc) hprod
    _ = (c*U^2+S*U)/eps^4 := by field_simp; ring
    _ ≤ n := hbudget

/-- Apply the integer communication budget directly to a squared residual estimate. -/
theorem at_target_from_ceiling {bound floor u P damping s c : ℝ} (n : ℕ)
    (hn : 0 < n) (ha : 0 < damping) (hP : 0 ≤ P) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hu : floor < u)
    (hbound : bound ≤ 4*P*Real.sqrt (s^2+c*n)/(damping*n) + floor)
    (hbudget : let H := 4*P/(damping*(u-floor))
      ⌈c*H^2+s*H⌉₊ ≤ n) : bound ≤ u := by
  let H := 4*P/(damping*(u-floor))
  have hd := sub_pos.mpr hu
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hceil : c*H^2+s*H ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbudget)
  have hunit := sharp_target hs hc hH hnR hceil
  have hscale := mul_le_mul_of_nonneg_right hunit hd.le
  have hid : H * Real.sqrt (s^2+c*n)/(n:ℝ) * (u-floor) =
      4*P*Real.sqrt (s^2+c*n)/(damping*n) := by
    dsimp only [H]
    field_simp [hd.ne', ha.ne', hnR.ne']
    ring
  rw [hid, one_mul] at hscale
  linarith

/-- Invert the residual estimate based on the mean squared penalty of rounds 1 through n. -/
theorem at_target_from_mean_ceiling {bound floor u P damping s c : ℝ} (n : ℕ)
    (hn : 0 < n) (ha : 0 < damping) (hP : 0 ≤ P) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hu : floor < u)
    (hbound : bound ≤ 4 * P * Real.sqrt (s ^ 2 + (n + 1) * c / 2) / (damping * n) + floor)
    (hbudget : let H := 4 * P / (damping * (u - floor))
      ⌈(c / 2) * H ^ 2 + Real.sqrt (s ^ 2 + c / 2) * H⌉₊ ≤ n) : bound ≤ u := by
  have hscaled : (Real.sqrt (s ^ 2 + c / 2)) ^ 2 + (c / 2) * n =
      s ^ 2 + (n + 1) * c / 2 := by
    rw [Real.sq_sqrt (add_nonneg (pow_nonneg hs 2) (by positivity))]
    ring
  exact at_target_from_ceiling n hn ha hP (Real.sqrt_nonneg _) (by positivity : 0 ≤ c / 2) hu
    (by simpa only [hscaled] using hbound) hbudget

end Convergence.MoreauBudget
