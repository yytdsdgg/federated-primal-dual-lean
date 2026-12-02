import Mathlib.LinearAlgebra.Matrix.Trace
import Convergence.CurrentL1

/-! Finite sparse PCA: the exact empirical identity in arbitrary dimension and a strict
counterexample on the Stiefel sphere of rank-one loadings. -/

namespace Convergence.SparsePCAAudit

noncomputable section
open Matrix
open scoped BigOperators Matrix

variable {D R I T : Type*} [Fintype D] [Fintype R]

/-- Uncentered empirical second moment. A finite sample index may encode repeated values. -/
def secondMoment (S : Finset T) (x : T → D → ℝ) : Matrix D D ℝ :=
  (S.card : ℝ)⁻¹ • ∑ t ∈ S, vecMulVec (x t) (x t)

theorem rank_one_trace (W : Matrix D R ℝ) (x : D → ℝ) :
    (Wᵀ * vecMulVec x x * W).trace = ∑ j, ((Wᵀ *ᵥ x) j) ^ 2 := by
  have h : Wᵀ * vecMulVec x x = vecMulVec (Wᵀ *ᵥ x) x := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k, ((Wᵀ *ᵥ x) j * x k) * W k j) = ((Wᵀ *ᵥ x) j) ^ 2
  calc
    _ = (Wᵀ *ᵥ x) j * ∑ k, x k * W k j := by simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by rw [pow_two]; congr 1; apply Finset.sum_congr rfl; intro k _; exact mul_comm _ _

theorem empirical_trace (W : Matrix D R ℝ) (S : Finset T) (x : T → D → ℝ) :
    (Wᵀ * secondMoment S x * W).trace =
      (S.card : ℝ)⁻¹ * ∑ t ∈ S, ∑ j, ((Wᵀ *ᵥ x t) j) ^ 2 := by
  simp only [secondMoment, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, rank_one_trace]

/-- Can be specialized to the Stiefel feasible set since the equality is pointwise. -/
theorem sparse_pca_objective (H : Finset I) (a : I → ℝ) (data : I → Finset T)
    (x : I → T → D → ℝ) (W : Matrix D R ℝ) (μ : ℝ) :
    (∑ i ∈ H, a i * ((data i).card : ℝ)⁻¹ *
      ∑ t ∈ data i, (-(∑ j, ((Wᵀ *ᵥ x i t) j) ^ 2) / 2)) +
        μ * (∑ k, ∑ j, |W k j|) =
    -(∑ i ∈ H, a i * (Wᵀ * secondMoment (data i) (x i) * W).trace) / 2 +
        μ * (∑ k, ∑ j, |W k j|) := by
  simp_rw [empirical_trace]
  congr 1
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_neg_distrib]
  ring

/-- For datum (3/5, 4/5), this is its squared loading, and the feasible circle is St(2,1). -/
def loading (p : ℝ × ℝ) : ℝ := (3 / 5 * p.1 + 4 / 5 * p.2) ^ 2
def feasible (p : ℝ × ℝ) : Prop := p.1 ^ 2 + p.2 ^ 2 = 1
def objective (μ : ℝ) (p : ℝ × ℝ) : ℝ := -loading p / 2 + μ * (|p.1| + |p.2|)

theorem leading_loading_suboptimal (μ : ℝ) (hμ : 9 / 20 < μ) :
    let v : ℝ × ℝ := (3 / 5, 4 / 5)
    let e : ℝ × ℝ := (0, 1)
    feasible v ∧ feasible e ∧ (∀ w, feasible w → loading w ≤ loading v) ∧
      objective μ e < objective μ v := by
  dsimp only
  refine ⟨by norm_num [feasible], by norm_num [feasible], ?_, ?_⟩
  · rintro ⟨a,b⟩ hw
    change a ^ 2 + b ^ 2 = 1 at hw
    have htop : loading (3 / 5, 4 / 5) = 1 := by norm_num [loading]
    rw [htop]
    change (3 / 5 * a + 4 / 5 * b) ^ 2 ≤ 1
    nlinarith [sq_nonneg (4 * a - 3 * b)]
  · norm_num [objective, loading, abs_of_nonneg]
    linarith

#print axioms rank_one_trace
#print axioms empirical_trace
#print axioms sparse_pca_objective
#print axioms leading_loading_suboptimal

end

end Convergence.SparsePCAAudit

