/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLaplacian
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedRows
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common reference mode for any rate on the joined graph

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- The two bridge endpoint amplitudes of the uniform input. -/
def tips (j : Fin m) := (ρ (2*m):ℂ) • (ket (false,j) + ket (true,j))

/-- Coordinates of the bridge-endpoint correction. -/
theorem tips_at (j : Fin m) (v : Vertex m) :
    tips j v = if v.2 = j then (ρ (2*m):ℂ) else 0 := by
  rcases v with ⟨_ | _,i⟩ <;> by_cases h : i = j <;> simp [tips,ket_at,h]

/-- The uniform state would be an adjacency eigenvector if the bridge
were omitted. These are exactly the two additional entries. -/
theorem apply_uniform (j : Fin m) :
    op (adjacency j) (start m) = ((m:ℂ)-1) • start m + tips j := by
  ext1 v
  rw [at_vertex,mulVec,dotProduct,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,tips_at]
  simp only [uniform,← Finset.sum_mul,degree]
  by_cases h : v.2 = j <;> simp [h]
  all_goals ring

/-- Every vertex has exactly one adjacent endpoint, including the
endpoints themselves. -/
theorem apply_tips (j : Fin m) : op (adjacency j) (tips j) = start m := by
  ext ⟨p,i⟩
  rw [adjacency,map_add,map_sub,map_one]
  change op (block m) (tips j) (p,i) - tips j (p,i) + op (bridge j) (tips j) (p,i) = _
  rw [block_action,bridge_action,uniform]
  by_cases h : i = j <;> simp [tips_at,h]

/-- The real positive root controlling the endpoint amplitudes. -/
theorem root (hm : 0 < m) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ ((m:ℝ)-1+d)*d = 1 := by
  have hn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let f := fun d : ℝ => ((m:ℝ)-1+d)*d
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 1 := by simp [f]
  have h₁ : 1 ≤ f 1 := by simpa [f] using hn
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1:ℝ) ∈ Icc _ _ from ⟨h₀,h₁⟩)
  exact ⟨d,hd.1,hd.2,he⟩

/-- The corrected reference vector need not be normalized. -/
def reference (j : Fin m) (d : ℝ) := start m + (d:ℂ) • tips j

/-- Exact adjacency eigenvector independent of the future hopping rates. -/
theorem reference_mode (j : Fin m) (h : ((m:ℝ)-1+d)*d = 1) :
    op (adjacency j) (reference j d) = (((m:ℝ)-1+d:ℝ):ℂ) • reference j d := by
  rw [reference,map_add,map_smul,apply_uniform,apply_tips,smul_add,← mul_smul,
    ← Complex.ofReal_mul,h,Complex.ofReal_one,one_smul]
  push_cast
  module

/-- At the nonbridge mark the correction is zero. -/
theorem reference_at (hi : i ≠ j) (d : ℝ) :
    reference j d (false,i) = ρ (2*m) := by
  rw [reference,PiLp.add_apply,PiLp.smul_apply,tips_at,uniform]
  simp [hi]

/-- The endpoint perturbation has small norm. -/
theorem reference_error (j : Fin m) (hd : 0 ≤ d) (hb : d ≤ 1) :
    ‖start m - reference j d‖ ≤ 2*ρ (2*m) := by
  have hp := rho_pos (show 0 < 2*m from Nat.mul_pos (by decide) (Nat.zero_lt_of_lt j.isLt))
  rw [reference,norm_sub_rev,add_sub_cancel_left,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hd]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  rw [tips,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hp.le
  exact (norm_add_le _ _).trans_eq (by rw [ket_norm,ket_norm];norm_num)

/-- Constant vector in the kernel of the true graph Laplacian. -/
theorem laplace_uniform (j : Fin m) : op (laplacian j) (start m) = 0 := by
  ext1 v
  rw [at_vertex,laplacian,sub_mulVec,Pi.sub_apply,mulVec_diagonal,mulVec,dotProduct]
  simp only [uniform,← Finset.sum_mul,sub_self,PiLp.zero_apply]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
