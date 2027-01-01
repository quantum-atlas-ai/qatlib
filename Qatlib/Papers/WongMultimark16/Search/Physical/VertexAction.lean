/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Layout
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexEliminate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjacency action on arbitrary marked positions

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

/-- Every vertex with amplitude one. -/
def whole (m : ℕ) : Vec m := indicator Finset.univ

/-- Uniform row totals when acting on the equal superposition. -/
theorem act_whole (m : ℕ) : op (adjacency m) (whole m) = (m:ℂ) • whole m := by
  ext1 v
  simp [at_state,Simplex.row,whole,ind_at]

/-- Acting on any marked pattern depends only on the counts and the
location of the opposite endpoints. -/
theorem Layout.action (h : Layout R F k) :
    op (adjacency m) (indicator F) =
      (k:ℂ) • indicator (rows R) - indicator F + indicator (reverseSet F) := by
  ext1 v
  rw [at_state]
  have hc : row (indicator F).ofLp v.1 = (k:ℂ) * indicator (rows R) v := by
    simp only [ind_at,in_rows]
    have he := congrArg (Nat.cast : ℕ → ℂ) (h v.1)
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at he
    simp only [Simplex.row,ind_at,he,mul_ite,mul_one,mul_zero]
  rw [hc]
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,ind_at,in_reverse]

/-- Row union under reversal. -/
theorem reverse_rows (R : Finset (Label m)) : reverseSet (rows R) = back R := by
  ext v
  rw [in_reverse,in_rows,in_back]
  rfl

/-- The row union feeds the opposite columns. -/
theorem act_rows (R : Finset (Label m)) :
    op (adjacency m) (indicator (rows R)) =
      ((m:ℂ)-1) • indicator (rows R) + indicator (back R) := by
  have h : Layout R (rows R) m := by
    intro i
    by_cases hi : i ∈ R <;> simp [in_rows,hi]
  rw [h.action,reverse_rows,sub_smul,one_smul]

/-- Summing the opposite columns over a clique omits the self-loop. -/
theorem back_sum (R : Finset (Label m)) (v : Vertex m) :
    row (indicator (back R)).ofLp v.1 = (R.card:ℂ) - indicator (rows R) v := by
  have hs := others (flag R) v.1
  have he : ∑ i, flag R i = (R.card:ℂ) := by simp [flag]
  rw [he] at hs
  simpa only [Simplex.row,ind_at,in_back,in_rows,flag] using hs

/-- The adjacency takes the column sum back to the constant state. -/
theorem act_back (R : Finset (Label m)) :
    op (adjacency m) (indicator (back R)) = (R.card:ℂ) • whole m - indicator (back R) := by
  ext1 v
  rw [at_state,back_sum]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,whole,ind_at,in_rows,in_back,
    Simplex.flip,Finset.mem_univ,ite_true]
  ring

end Qatlib.Papers.WongMultimark16.Search.Physical
