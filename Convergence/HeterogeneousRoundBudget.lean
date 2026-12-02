import Convergence.Certificates

/-! Finite path estimates for client-specific penalties. The server and client
descent bounds are the separate geometric inputs. The exact round energy
identity specifies when the reset and dual increments enter. For the horizon
result, index j names broadcast j+2, with dissipation from rounds j and j+1. -/

namespace Convergence.HeterogeneousRoundBudget

open scoped BigOperators

/-- Sum the changes of the same anchored true local block at its E successive
feasible points, then average over the honest clients. Reset and dual costs
remain signed. The metric work is the full tangent quadratic form. -/
theorem round_from_block_changes {ι : Type*} (I : Finset ι) (E : ℕ)
    (α reset dual : ι → ℝ) (block work geom batch step : ι → ℕ → ℝ)
    {Lold Lnew Jold Jnew serverWork tangent normal : ℝ} (hα : ∀ i ∈ I, 0 ≤ α i)
    (hidentity : Lnew - Lold = Jnew - Jold +
      ∑ i ∈ I, α i * (reset i + (block i E - block i 0) + dual i))
    (hserver : Jnew - Jold ≤ -serverWork + tangent + normal)
    (hclient : ∀ i ∈ I, ∀ k < E, block i (k + 1) - block i k ≤
      -work i k + (geom i k + batch i k * step i k)) :
    Lnew - Lold ≤ -(serverWork + ∑ i ∈ I, α i * ∑ k ∈ Finset.range E, work i k) +
      ((∑ i ∈ I, α i * reset i) + (∑ i ∈ I, α i * dual i) + tangent + normal +
       ∑ i ∈ I, α i * ∑ k ∈ Finset.range E, (geom i k + batch i k * step i k)) := by
  have hblock (i) (hi : i ∈ I) : block i E - block i 0 ≤
      -(∑ k ∈ Finset.range E, work i k) +
       ∑ k ∈ Finset.range E, (geom i k + batch i k * step i k) := by
    have h := Finset.sum_le_sum (s := Finset.range E)
      (fun k hk => hclient i hi k (Finset.mem_range.mp hk))
    rwa [Finset.sum_range_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  have hsum := Finset.sum_le_sum (s := I) (fun i hi =>
    mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_left (hblock i hi) (reset i)) (dual i))
      (hα i hi))
  rw [hidentity]
  apply (add_le_add hserver hsum).trans_eq
  simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Each interior round occurs at most twice in the sum of the two-round
energy terms in the smooth-gradient estimate. -/
theorem adjacent_sum (D : ℕ → ℝ) (n : ℕ) (hzero : 0 ≤ D 0) (hend : 0 ≤ D n) :
    (∑ j ∈ Finset.range n, (D j + D (j + 1))) ≤
      2 * ∑ j ∈ Finset.range (n + 1), D j := by
  have hdiff := Finset.sum_range_sub D n
  rw [Finset.sum_sub_distrib] at hdiff
  rw [Finset.sum_add_distrib, Finset.sum_range_succ]
  linarith

/-- Sum the pathwise descent bound through the last charged round. -/
theorem total_dissipation (energy D error : ℕ → ℝ) (n : ℕ)
    (hr : ∀ j < n, energy (j + 1) - energy j ≤ -D j + error j) :
    (∑ j ∈ Finset.range n, D j) ≤ energy 0 - energy n +
      ∑ j ∈ Finset.range n, error j := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => hr j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  linarith

/-- The numerator before division by the public weight mass Q. The error and
dissipation sequences include round zero, while q and b start at round one. -/
def numerator (energy error q b : ℕ → ℝ) (C : ℝ) (n : ℕ) : ℝ :=
  4 * C * (energy 0 - energy (n + 1) + ∑ j ∈ Finset.range (n + 1), error j) +
    2 * ∑ j ∈ Finset.range n, q j * b j ^ 2

/-- Sum the two-round smooth-gradient estimates with q_j t_j² ≤ C. All
comparisons are finite and hold for each realized sequence of reports. -/
theorem smooth_path_sum (energy D error q b t grad : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hC : 0 ≤ C) (hD : ∀ j ≤ n, 0 ≤ D j) (hq : ∀ j < n, 0 ≤ q j)
    (ht : ∀ j < n, q j * t j ^ 2 ≤ C) (hg : ∀ j < n, 0 ≤ grad j)
    (hforce : ∀ j < n, grad j ≤ b j + t j * √(D j + D (j + 1)))
    (hr : ∀ j < n + 1, energy (j + 1) - energy j ≤ -D j + error j) :
    (∑ j ∈ Finset.range n, q j * grad j ^ 2) ≤ numerator energy error q b C n := by
  have hpoint (j : ℕ) (hj : j < n) : q j * grad j ^ 2 ≤
      2 * (q j * b j ^ 2) + 2 * C * (D j + D (j + 1)) := by
    have hpos := add_nonneg (hD j hj.le) (hD _ hj)
    have hupper := hforce j hj
    have hsq := (sq_le_sq₀ (hg j hj) ((hg j hj).trans hupper)).mpr hupper
    have h2 : grad j ^ 2 ≤ 2 * b j ^ 2 + 2 * t j ^ 2 * (D j + D (j + 1)) := by
      have hyoung : (b j + t j * √(D j + D (j + 1))) ^ 2 ≤
          2 * b j ^ 2 + 2 * (t j * √(D j + D (j + 1))) ^ 2 := by
        nlinarith only [sq_nonneg (b j - t j * √(D j + D (j + 1)))]
      rw [mul_pow, Real.sq_sqrt hpos] at hyoung
      simpa only [mul_assoc] using hsq.trans hyoung
    nlinarith only [mul_le_mul_of_nonneg_left h2 (hq j hj),
      mul_le_mul_of_nonneg_right (ht j hj) hpos]
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => hpoint j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hlag := adjacent_sum D n (hD 0 (Nat.zero_le _)) (hD n le_rfl)
  have hpay := total_dissipation energy D error (n + 1) hr
  unfold numerator
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hlag hC, mul_le_mul_of_nonneg_left hpay hC]

/-- The minimum is over actual broadcasts on this path. The support defect
bias is β μ N η and the pointwise comparison is the retracted Moreau bridge.
No probabilistic output selection or uniform bound in n is needed. -/
theorem retracted_path_min (energy D error q b t grad residual : ℕ → ℝ)
    (C bias : ℝ) (n : ℕ) (hn : 0 < n) (hC : 0 ≤ C) (hbias : 0 ≤ bias)
    (hD : ∀ j ≤ n, 0 ≤ D j) (hq : ∀ j < n, 0 < q j)
    (ht : ∀ j < n, q j * t j ^ 2 ≤ C) (hg : ∀ j < n, 0 ≤ grad j)
    (hforce : ∀ j < n, grad j ≤ b j + t j * √(D j + D (j + 1)))
    (hr : ∀ j < n + 1, energy (j + 1) - energy j ≤ -D j + error j)
    (hbridge : ∀ j < n, residual j ^ 2 ≤ 4 * grad j ^ 2 + bias) :
    (Finset.range n).inf' ⟨0, Finset.mem_range.mpr hn⟩ residual ≤
      2 * √(numerator energy error q b C n / ∑ j ∈ Finset.range n, q j) + √bias := by
  have hsum := smooth_path_sum energy D error q b t grad C n hC hD
    (fun j hj => (hq j hj).le) ht hg hforce hr
  have hmass : 0 < ∑ j ∈ Finset.range n, q j :=
    Finset.sum_pos (fun j hj => hq j (Finset.mem_range.mp hj)) ⟨0, Finset.mem_range.mpr hn⟩
  obtain ⟨j, hj, hmean⟩ := Certificates.exists_iterate_le_weighted_average q grad n hn hq
  let B := numerator energy error q b C n / ∑ k ∈ Finset.range n, q k
  have hB : grad j ^ 2 ≤ B := hmean.trans (div_le_div_of_nonneg_right hsum hmass.le)
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hB
  apply (Finset.inf'_le residual (Finset.mem_range.mpr hj)).trans
  change residual j ≤ 2 * √B + √bias
  by_contra! h
  have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * √B + √bias) h
  nlinarith only [hsq, hbridge j hj, hB, Real.sq_sqrt hB0, Real.sq_sqrt hbias,
    mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg bias)]

end Convergence.HeterogeneousRoundBudget
