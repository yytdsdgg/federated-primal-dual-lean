import Convergence.CurrentL1

namespace Convergence.ServerGrowth

theorem level_radius {A B t L : ℝ} (hb : 0 ≤ B)
    (ht : 0 ≤ t) (hl : 0 ≤ L) (h : A^2 - B^2 ≤ 2*t*L*(A+B)) : A ≤ B+2*t*L := by
  by_contra! hn
  have hp : 0 < A+B := by nlinarith [mul_nonneg ht hl]
  nlinarith [mul_pos (sub_pos.mpr hn) hp]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open scoped InnerProductSpace

theorem normal_radius (p z g : V) {B t L : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ L)
    (hb : 0 ≤ B) (hg : ‖g‖ ≤ L)
    (h : ‖p-z‖^2 - B^2 ≤ 2*t*L*(‖p-z‖+B)) :
    ‖(p-z) + t • g‖ ≤ B + 3*t*L := by
  have he := level_radius hb ht hl h
  have hu := norm_add_le (p-z) (t • g)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hu
  linarith [mul_le_mul_of_nonneg_left hg ht]

theorem server_growth (p q z g : V) (r : V → ℝ) {t C : ℝ} (ht : 0 ≤ t)
    (hs : ⟪g,q-p⟫_ℝ ≤ r q-r p)
    (hc : -C*‖(p-z)+t • g‖*‖q-p‖^2 ≤ ⟪(p-z)+t • g,q-p⟫_ℝ) :
    (1/2-C*‖(p-z)+t • g‖)*‖q-p‖^2 ≤
      (‖q-z‖^2/2+t*r q) - (‖p-z‖^2/2+t*r p) := by
  have he := norm_add_sq_real (p-z) (q-p)
  rw [show p-z+(q-p) = q-z by abel] at he
  rw [inner_add_left, real_inner_smul_left] at hc
  nlinarith [mul_le_mul_of_nonneg_left hs ht]

omit [InnerProductSpace ℝ V] in
theorem unique_of_growth (p q : V) {c gap : ℝ} (hc : 0 < c)
    (hg : c*‖q-p‖^2 ≤ gap) (hq : gap ≤ 0) : q = p := by
  by_contra hn
  have hp := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  linarith

open CurrentL1 in
theorem l1_level_radius {n : ℕ} (p y z : Vec n) {t lam : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ lam)
    (hf : ‖p-z‖^2/2+t*lam*l1 p ≤ ‖y-z‖^2/2+t*lam*l1 y) :
    ‖p-z‖ ≤ ‖y-z‖ + 2*t*(lam*Real.sqrt n) := by
  apply level_radius (norm_nonneg _) ht (mul_nonneg hl (Real.sqrt_nonneg _))
  have htri := norm_add_le (y-z) (z-p)
  rw [show y-z+(z-p) = y-p by abel, norm_sub_rev z p] at htri
  have hdiff := (l1_sub_le y p).trans
    (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hdiff (mul_nonneg ht hl)]

#print axioms l1_level_radius
#print axioms level_radius
#print axioms normal_radius
#print axioms server_growth
#print axioms unique_of_growth
end Convergence.ServerGrowth


