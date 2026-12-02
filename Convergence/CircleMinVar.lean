import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The one-round MinVar comparison on the Euclidean unit circle

All geometry is in Cartesian coordinates with the squared Euclidean distance below.
The three reports have equal weights, and a candidate honest subset has two members.
-/

namespace Convergence.CircleMinVar

noncomputable section

abbrev Point := ℝ × ℝ

def distSq (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def unit (p : Point) : Prop := p.1 ^ 2 + p.2 ^ 2 = 1

def mean (p q : Point) : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

theorem pair_variance (p q : Point) :
    (distSq p (mean p q) + distSq q (mean p q)) / 2 = distSq p q / 4 := by
  unfold distSq mean
  ring

/-- Minimizing pairwise squared distance minimizes variance; ties use lexicographic order. -/
def minVar (p q r : Point) : Point :=
  if distSq p q ≤ distSq p r ∧ distSq p q ≤ distSq q r then mean p q
  else if distSq p r ≤ distSq q r then mean p r
  else mean q r

def base : Point := (1, 0)

/-- Orthogonal projections onto the tangent and normal axes at (1,0). -/
def tangent (p : Point) : Point := (0, p.2)

def normal (p : Point) : Point := (p.1, 0)

def separate (p q r : Point) : Point :=
  tangent (minVar (tangent p) (tangent q) (tangent r)) +
    normal (minVar (normal p) (normal q) (normal r))

theorem ambient_reports {a : ℝ} (ha : 0 < a) :
    minVar (0, 0) (2 * a, 0) (0, a) = (0, a / 2) := by
  have h₁ : ¬ distSq (0, 0) (2 * a, 0) ≤ distSq (0, 0) (0, a) := by
    simp only [distSq]
    nlinarith [sq_pos_of_pos ha]
  have h₂ : distSq (0, 0) (0, a) ≤ distSq (2 * a, 0) (0, a) := by
    simp only [distSq]
    nlinarith [sq_nonneg a]
  unfold minVar
  rw [if_neg (fun h => h₁ h.1), if_pos h₂]
  simp [mean]

theorem separate_reports {a : ℝ} (ha : 0 < a) :
    separate (0, 0) (2 * a, 0) (0, a) = (0, 0) := by
  have h : 0 < a ^ 2 := sq_pos_of_pos ha
  have h' : 0 < (2 * a) ^ 2 := by positivity
  simp [separate, tangent, normal, minVar, distSq, h.not_le, h'.not_le, h.le, h'.le, mean]

def radius (c : Point) : ℝ := Real.sqrt (c.1 ^ 2 + c.2 ^ 2)

def project (c : Point) : Point := (c.1 / radius c, c.2 / radius c)

theorem project_unit (c : Point) (hc : 0 < radius c) : unit (project c) := by
  have hs := Real.sq_sqrt (show 0 ≤ c.1 ^ 2 + c.2 ^ 2 by positivity)
  change radius c ^ 2 = _ at hs
  change (c.1 / radius c) ^ 2 + (c.2 / radius c) ^ 2 = 1
  field_simp [hc.ne']
  linarith

/-- Radial projection is the unique nearest circle point at positive radius. -/
theorem projection_gap (c z : Point) (hc : 0 < radius c) (hz : unit z) :
    distSq z c - distSq (project c) c = radius c * distSq z (project c) := by
  let x := project c
  have hx : x.1 ^ 2 + x.2 ^ 2 = 1 := project_unit c hc
  have h₁ : radius c * x.1 = c.1 := by
    change radius c * (c.1 / radius c) = c.1
    field_simp
  have h₂ : radius c * x.2 = c.2 := by
    change radius c * (c.2 / radius c) = c.2
    field_simp
  change (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 -
    ((x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) =
      radius c * ((z.1 - x.1) ^ 2 + (z.2 - x.2) ^ 2)
  generalize radius c = t at h₁ h₂ ⊢
  unfold unit at hz
  rw [← h₁, ← h₂]
  linear_combination (1 - t) * (hz - hx)

def step (θ : ℝ) (d : Point) : Point := project (1 + θ * d.1, θ * d.2)

theorem project_unique_nearest (c z : Point) (hc : 0 < radius c) (hz : unit z) :
    distSq (project c) c ≤ distSq z c ∧
      (distSq (project c) c = distSq z c → z = project c) := by
  have hgap := projection_gap c z hc hz
  have hn : 0 ≤ distSq z (project c) := by unfold distSq; positivity
  refine ⟨by linarith [mul_nonneg hc.le hn], ?_⟩
  intro heq
  have hprod : radius c * distSq z (project c) = 0 := by linarith
  have hzero := (mul_eq_zero.mp hprod).resolve_left hc.ne'
  unfold distSq at hzero
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (z.2 - (project c).2)]
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (z.1 - (project c).1)]

def honestObjective (σ a : ℝ) (z : Point) : ℝ :=
  σ / 2 * distSq z (1 + a, 0)

theorem objective_difference {σ a : ℝ} {z : Point} (hz : unit z) :
    honestObjective σ a z - honestObjective σ a base = σ * (1 + a) * (1 - z.1) := by
  unfold honestObjective distSq base
  unfold unit at hz
  linear_combination (σ / 2) * hz

/-- Proposition 4.4. Both points are produced by the specified MinVar server maps.
The separated point minimizes the honest block, and the ambient point has the strict gap (4.8).
The statement allows any positive safeguarded ambient step and any separate-channel step. -/
theorem strict_improvement {σ a θ : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hθ : 0 < θ)
    (θsep : ℝ) :
    let xAmb := step θ (minVar (0, 0) (2 * a, 0) (0, a))
    let xSep := step θsep (separate (0, 0) (2 * a, 0) (0, a))
    let gap := honestObjective σ a xAmb - honestObjective σ a xSep
    xSep = base ∧ unit xAmb ∧
      (∀ z, unit z → honestObjective σ a xSep ≤ honestObjective σ a z) ∧
      gap = σ * (1 + a) * (1 - 1 / Real.sqrt (1 + (θ * a / 2) ^ 2)) ∧ 0 < gap := by
  dsimp only
  rw [ambient_reports ha, separate_reports ha]
  have sep_eq : step θsep (0, 0) = base := by simp [step, project, radius, base]
  rw [sep_eq]
  let b := θ * a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 1 < Real.sqrt (1 + b ^ 2) := by
    have := Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (1 + b ^ 2), sq_pos_of_pos hb]
  have hstep : step θ (0, a / 2) = project (1, b) := by
    simp [step, b, mul_div_assoc]
  rw [hstep]
  have hrad : radius (1, b) = Real.sqrt (1 + b ^ 2) := by simp [radius]
  have hunit := project_unit (1, b) (hrad ▸ (zero_lt_one.trans hr))
  have hcoord : (project (1, b)).1 = 1 / Real.sqrt (1 + b ^ 2) := by
    change 1 / radius (1, b) = _
    rw [hrad]
  have hgap := objective_difference (σ := σ) (a := a) hunit
  rw [hcoord] at hgap
  refine ⟨rfl, hunit, ?_, hgap, ?_⟩
  · intro z hz
    have hle : z.1 ≤ 1 := by
      unfold unit at hz
      nlinarith [sq_nonneg z.2, sq_nonneg (z.1 - 1)]
    have h := objective_difference (σ := σ) (a := a) hz
    linarith [mul_nonneg (show 0 ≤ σ * (1 + a) by positivity) (sub_nonneg.mpr hle)]
  · rw [hgap]
    have hlt := (div_lt_one (zero_lt_one.trans hr)).2 hr
    exact mul_pos (by positivity) (sub_pos.mpr hlt)

#print axioms pair_variance
#print axioms ambient_reports
#print axioms separate_reports
#print axioms project_unit
#print axioms projection_gap
#print axioms project_unique_nearest
#print axioms objective_difference
#print axioms strict_improvement

end

end Convergence.CircleMinVar
