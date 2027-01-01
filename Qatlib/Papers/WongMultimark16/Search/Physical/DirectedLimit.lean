/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.DirectedExpansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal and projected first-order limits of Figures 13 and 15

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

namespace Directed

/-- The coefficient matrix after removing the leading diagonal. -/
theorem correction_limit (k : ℕ) (i j : Fin 3) :
    Tendsto (fun m => correction k (ρ m) (coefficient m k) i j) atTop
      (𝓝 (correction k 0 (Real.sqrt k) i j)) := by
  have ht : Continuous (fun z : ℝ × ℝ => correction k z.1 z.2 i j) := by
    fin_cases i <;> fin_cases j <;> simp [correction] <;> fun_prop
  exact (ht.tendsto _).comp (rho_limit.prodMk_nhds (coefficient_limit k))

/-- The three basis colors have the claimed leading diagonal at fixed β=Mγ. -/
theorem leading (k : ℕ) (β : ℝ) (i j : Fin 3) :
    Tendsto (fun m => (data m k).reduced (β/m) i j) atTop (𝓝 (primary β i j)) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp rho_limit
  have hs := (((hr.const_mul (-(β:ℂ))).mul
    (correction_limit k i j)).const_add (primary β i j))
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*k)] with m hm hk
  rw [expansion hm hk]
  rfl

/-- The physical coefficient on the M^(-1/2) scale at β=1. -/
theorem perturbation (k : ℕ) (i j : Fin 3) :
    Tendsto (fun m : ℕ => (Real.sqrt m:ℂ) *
      ((data m k).reduced (1/m) i j - primary 1 i j)) atTop
        (𝓝 (-(correction k 0 (Real.sqrt k) i j))) := by
  apply (correction_limit k i j).neg.congr'
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*k)] with m hm hk
  have he : (Real.sqrt m:ℂ)*(ρ m:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,sqrt_rho hm,Complex.ofReal_one]
  rw [expansion hm hk,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_sub_cancel_left,Complex.ofReal_one,neg_one_mul,neg_mul,mul_neg,← mul_assoc,he,one_mul]

/-- Projecting the first-order matrix to the two degenerate colors
gives the signed two-dimensional eigenpair. -/
theorem projected (k : ℕ) :
    let P := (-correction k 0 (Real.sqrt k)).submatrix
      (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE (by decide : 2 ≤ 3))
    P *ᵥ ![1,1] = (-(Real.sqrt k:ℂ)) • ![1,1] ∧
    P *ᵥ ![-1,1] = (Real.sqrt k:ℂ) • ![-1,1] := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [mulVec,dotProduct,Fin.sum_univ_succ,correction,Matrix.submatrix_apply,Fin.castLE]

end Directed

end Qatlib.Papers.WongMultimark16.Search.Physical
