/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided size estimate of the common-gap adiabatic functional

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- The interior integrand alone supplies a lower bound. The upper bound is uniform
in the interpolation point and pulse duration. -/
theorem integrand_scale (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖)
    (hs : s ∈ Icc (0:ℝ) 1) :
    3*‖F-G‖^2/gap^3 ≤ pathRate (slope F G y) (secondPath F G y) (fun _ => gap) s ∧
    pathRate (slope F G y) (secondPath F G y) (fun _ => gap) s ≤ 23/2*‖F-G‖^2/gap^3 := by
  obtain ⟨h₁,h₂,h₃⟩ := actual_bounds hf hg hy hb hs
  have hp := pow_le_pow_left₀ (by positivity) h₁ 2
  have hq := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have hh := mul_le_mul h₃ hd hl.le (by positivity)
  unfold pathRate
  constructor
  · field_simp
    linarith only [hp,sq_nonneg ‖F-G‖,
      mul_nonneg hl.le (norm_nonneg (secondPath F G y s))]
  field_simp
  linarith only [hh,hq,sq_nonneg ‖F-G‖]

/-- The two endpoint contributions together are at most 5/2 times the main scale. -/
theorem endpoints (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖) :
    ‖slope F G y 0‖/gap^2 + ‖slope F G y 1‖/gap^2 ≤ 5/2*‖F-G‖^2/gap^3 := by
  have h₀ := (actual_bounds hf hg hy hb (left_mem_Icc.mpr zero_le_one)).2.1
  have h₁ := (actual_bounds hf hg hy hb (right_mem_Icc.mpr zero_le_one)).2.1
  field_simp
  linarith only [mul_le_mul h₀ hd hl.le (by positivity),
    mul_le_mul h₁ hd hl.le (by positivity),sq_nonneg ‖F-G‖]

/-- Scale of the full integral in (22) over an interval of length one. -/
theorem integral_scale (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖) :
    let f := pathRate (slope F G y) (secondPath F G y) (fun _ => gap)
    3*‖F-G‖^2/gap^3 ≤ (∫ s in (0:ℝ)..1, f s) ∧
    (∫ s in (0:ℝ)..1, f s) ≤ 23/2*‖F-G‖^2/gap^3 := by
  intro f
  have hi : IntervalIntegrable f volume 0 1 := by
    have hh : ContinuousOn (fun s => weight F G gap y s * y) (Icc 0 1) :=
      (continuous_weight hf hg hy hb gap).mul continuousOn_const
    simp only [weight,div_mul_cancel₀ _ hy.ne'] at hh
    exact hh.intervalIntegrable_of_Icc zero_le_one
  have hc {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) := integrand_scale hf hg hy hb hl hd hs
  have h₁ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
    (fun _ hs => (hc hs).1)
  have h₂ := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
    (fun _ hs => (hc hs).2)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using And.intro h₁ h₂

/-- The same pair of constants works at every pulse duration in the short-step regime. -/
theorem scale (hf : F.IsHermitian) (hg : G.IsHermitian) (hm : 0 < M)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖) :
    3*‖F-G‖^2/(M*y*gap^3) ≤ objective F G M gap y ∧
      objective F G M gap y ≤ 14*‖F-G‖^2/(M*y*gap^3) := by
  obtain ⟨ha,hb'⟩ := integral_scale hf hg hy hb hl hd
  have hc := endpoints hf hg hy hb hl hd
  have ht : 0 ≤ 1/(M*y) := by positivity
  rw [objective,path_budget_eq]
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ha ht)
  refine (add_le_add (mul_le_mul_of_nonneg_left hc ht)
    (mul_le_mul_of_nonneg_left hb' ht)).trans_eq ?_
  ring

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
