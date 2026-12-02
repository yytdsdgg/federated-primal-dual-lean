import Convergence.CurrentComposite
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!+# Entrywise l1 on genuine finite-dimensional Euclidean space

Coordinates carry the Euclidean l2 inner product, not the sup norm on a plain function space.
The coordinate supporting inequalities, convexity and sqrt-dimension Lipschitz constant are
proved here. No global supporting inequality or l1 Lipschitz conclusion is assumed.
-/

open scoped InnerProductSpace BigOperators

namespace Convergence.CurrentL1

noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The actual entrywise l1 function in fixed orthonormal Euclidean coordinates. -/
def l1 {n : ℕ} (x : Vec n) : ℝ := ∑ j, |x j|

/-- A supporting sign vector, choosing the admissible value 1 at zero coordinates. -/
def supportVector {n : ℕ} (x : Vec n) : Vec n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j => if 0 ≤ x j then 1 else -1)

theorem supportVector_abs_le_one {n : ℕ} (x : Vec n) (j : Fin n) :
    |supportVector x j| ≤ 1 := by
  simp only [supportVector, WithLp.equiv_symm_pi_apply]
  split <;> norm_num

theorem supportVector_mul {n : ℕ} (x : Vec n) (j : Fin n) :
    supportVector x j * x j = |x j| := by
  simp only [supportVector, WithLp.equiv_symm_pi_apply]
  split_ifs with hj
  · simp [abs_of_nonneg hj]
  · simp [abs_of_neg (lt_of_not_ge hj)]

/-- Coordinate support proves the true global convex subgradient inequality. -/
theorem subgradient_of_coordinates {n : ℕ} (a zeta : Vec n)
    (hbound : ∀ j, |zeta j| ≤ 1)
    (hsupport : ∀ j, zeta j * a j = |a j|) :
    CurrentComposite.IsSubgradient l1 a zeta := by
  intro x
  have hcoord : ∀ j, |a j| + zeta j * (x j - a j) ≤ |x j| := by
    intro j
    have hprod : zeta j * x j ≤ |x j| := by
      calc
        zeta j * x j ≤ |zeta j * x j| := le_abs_self _
        _ = |zeta j| * |x j| := abs_mul _ _
        _ ≤ 1 * |x j| := mul_le_mul_of_nonneg_right (hbound j) (abs_nonneg _)
        _ = |x j| := one_mul _
    rw [← hsupport j]
    nlinarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoord j)
  simpa [l1, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, mul_comm,
    Finset.sum_add_distrib] using hsum

/-- A concrete supporting vector exists at every point, including coordinate zeros. -/
theorem supportVector_isSubgradient {n : ℕ} (a : Vec n) :
    CurrentComposite.IsSubgradient l1 a (supportVector a) :=
  subgradient_of_coordinates a (supportVector a)
    (supportVector_abs_le_one a) (supportVector_mul a)

/-- The norm of every coordinate-admissible support vector is at most sqrt n. -/
theorem coordinate_bound_norm {n : ℕ} (zeta : Vec n)
    (hbound : ∀ j, |zeta j| ≤ 1) : ‖zeta‖ ≤ Real.sqrt (n : ℝ) := by
  have hsqcoord : ∀ j, (zeta j) ^ 2 ≤ 1 := by
    intro j
    have hh := mul_self_le_mul_self (abs_nonneg (zeta j)) (hbound j)
    nlinarith [sq_abs (zeta j)]
  have hsum : ∑ j, (zeta j) ^ 2 ≤ (n : ℝ) := by
    calc
      (∑ j, (zeta j) ^ 2) ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => hsqcoord j)
      _ = (n : ℝ) := by simp
  have hsq : ‖zeta‖ ^ 2 ≤ (n : ℝ) := by
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hsum
  nlinarith [norm_nonneg zeta, Real.sqrt_nonneg (n : ℝ),
    Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem supportVector_norm {n : ℕ} (a : Vec n) :
    ‖supportVector a‖ ≤ Real.sqrt (n : ℝ) :=
  coordinate_bound_norm (supportVector a) (supportVector_abs_le_one a)

/-- The one-sided global Lipschitz bound follows from proved support certificates. -/
theorem l1_sub_le {n : ℕ} (x y : Vec n) :
    l1 x - l1 y ≤ Real.sqrt (n : ℝ) * ‖x - y‖ := by
  have hs := supportVector_isSubgradient x y
  have hc := real_inner_le_norm (supportVector x) (x - y)
  have hn := mul_le_mul_of_nonneg_right (supportVector_norm x) (norm_nonneg (x - y))
  simp only [inner_sub_right] at hs hc
  linarith

/-- The actual global sqrt n Lipschitz constant, including dimension zero. -/
theorem l1_lipschitz {n : ℕ} (x y : Vec n) :
    |l1 x - l1 y| ≤ Real.sqrt (n : ℝ) * ‖x - y‖ := by
  have hxy := l1_sub_le x y
  have hyx := l1_sub_le y x
  rw [norm_sub_rev y x] at hyx
  exact abs_le.mpr ⟨by linarith, hxy⟩

/-- Every true l1 subgradient has the required norm bound, not only the chosen sign vector. -/
theorem subgradient_norm {n : ℕ} (a zeta : Vec n)
    (hsub : CurrentComposite.IsSubgradient l1 a zeta) :
    ‖zeta‖ ≤ Real.sqrt (n : ℝ) := by
  have hs := hsub (a + zeta)
  have hl := l1_sub_le (a + zeta) a
  have hdiff : a + zeta - a = zeta := by abel
  rw [hdiff, real_inner_self_eq_norm_sq] at hs
  rw [hdiff] at hl
  have hsq : ‖zeta‖ ^ 2 ≤ Real.sqrt (n : ℝ) * ‖zeta‖ := by linarith
  by_cases hz : ‖zeta‖ = 0
  · rw [hz]
    exact Real.sqrt_nonneg _
  · have hp : 0 < ‖zeta‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_right hp).mp
    nlinarith

/-- Actual convexity of the entrywise l1 function on the entire Euclidean space. -/
theorem l1_convex {n : ℕ} : ConvexOn ℝ Set.univ (@l1 n) := by
  refine ⟨convex_univ, ?_⟩
  intro x _hx y _hy a b ha hb _hab
  have hcoord : ∀ j, |a * x j + b * y j| ≤ a * |x j| + b * |y j| := by
    intro j
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x j) (b * y j)
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoord j)
  simpa only [l1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- The generic B1 transfer is now instantiated by the actual l1 function and coordinate data. -/
theorem l1_epsilon_transfer {n : ℕ} (s a zeta : Vec n)
    (hbound : ∀ j, |zeta j| ≤ 1)
    (hsupport : ∀ j, zeta j * a j = |a j|) :
    CurrentComposite.IsEpsSubgradient l1 s zeta
      (CurrentComposite.bregman l1 s a zeta) ∧
      0 ≤ CurrentComposite.bregman l1 s a zeta ∧
      CurrentComposite.bregman l1 s a zeta ≤ 2 * Real.sqrt (n : ℝ) * ‖s - a‖ := by
  have hs := subgradient_of_coordinates a zeta hbound hsupport
  exact ⟨CurrentComposite.subgradient_transfer l1 s a zeta hs,
    CurrentComposite.bregman_nonneg l1 s a zeta hs,
    CurrentComposite.bregman_le_lipschitz l1 s a zeta (Real.sqrt (n : ℝ))
      (l1_lipschitz s a) (coordinate_bound_norm zeta hbound)⟩

/-- B1 for an arbitrary genuine l1 subgradient, with all Lipschitz/norm interfaces discharged. -/
theorem l1_epsilon_transfer_of_subgradient {n : ℕ} (s a zeta : Vec n)
    (hsub : CurrentComposite.IsSubgradient l1 a zeta) :
    CurrentComposite.IsEpsSubgradient l1 s zeta
      (CurrentComposite.bregman l1 s a zeta) ∧
      0 ≤ CurrentComposite.bregman l1 s a zeta ∧
      CurrentComposite.bregman l1 s a zeta ≤ 2 * Real.sqrt (n : ℝ) * ‖s - a‖ :=
  ⟨CurrentComposite.subgradient_transfer l1 s a zeta hsub,
    CurrentComposite.bregman_nonneg l1 s a zeta hsub,
    CurrentComposite.bregman_le_lipschitz l1 s a zeta (Real.sqrt (n : ℝ))
      (l1_lipschitz s a) (subgradient_norm a zeta hsub)⟩

end

end Convergence.CurrentL1

#print axioms Convergence.CurrentL1.supportVector_abs_le_one
#print axioms Convergence.CurrentL1.supportVector_mul
#print axioms Convergence.CurrentL1.subgradient_of_coordinates
#print axioms Convergence.CurrentL1.supportVector_isSubgradient
#print axioms Convergence.CurrentL1.coordinate_bound_norm
#print axioms Convergence.CurrentL1.supportVector_norm
#print axioms Convergence.CurrentL1.l1_sub_le
#print axioms Convergence.CurrentL1.l1_lipschitz
#print axioms Convergence.CurrentL1.subgradient_norm
#print axioms Convergence.CurrentL1.l1_convex
#print axioms Convergence.CurrentL1.l1_epsilon_transfer
#print axioms Convergence.CurrentL1.l1_epsilon_transfer_of_subgradient
