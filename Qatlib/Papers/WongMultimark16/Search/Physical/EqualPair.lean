/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoMarks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The invariant balanced subspace of every two-mark configuration

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- Equal readout after every number of free adjacency steps. -/
def balanced (a b : Vertex m) : Submodule ℂ (Vec m) where
  carrier := {x | ∀ n : ℕ, op (adjacency m ^ n) x a = op (adjacency m ^ n) x b}
  add_mem' := by
    intro x y hx hy n
    rw [map_add,PiLp.add_apply,PiLp.add_apply,hx n,hy n]
  zero_mem' := by
    intro n
    rw [map_zero]
    rfl
  smul_mem' := by
    intro c x hx n
    rw [map_smul,PiLp.smul_apply,PiLp.smul_apply,hx n]

variable {a b : Vertex m} {x : Vec m}

/-- Free adjacency takes the next power in the defining sequence. -/
theorem balanced_step (hx : x ∈ balanced a b) : op (adjacency m) x ∈ balanced a b := by
  intro n
  have he := hx (n+1)
  rw [pow_succ,map_mul] at he
  exact he

/-- The uniform counting state is an eigenstate of every free power. -/
theorem whole_power (m n : ℕ) : op (adjacency m ^ n) (whole m) = (m:ℂ)^n • whole m := by
  induction n with
  | zero => rw [pow_zero,map_one,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',map_mul,pow_succ']
    change op (adjacency m) (op (adjacency m ^ n) (whole m)) = _
    rw [ih,map_smul,act_whole,← mul_smul,mul_comm]

/-- Zero steps give equality of the two actual marked coordinates. -/
theorem balanced_at (hx : x ∈ balanced a b) : x a = x b := by
  have he := hx 0
  rw [pow_zero,map_one] at he
  exact he

/-- The entire two-mark oracle acts through the one balanced combination. -/
theorem balanced_oracle (hx : x ∈ balanced a b) :
    op (oracle {a,b}) x = x a • indicator {a,b} := by
  ext1 v
  rw [oracle_at,PiLp.smul_apply,ind_at,smul_eq_mul]
  by_cases he : v ∈ ({a,b} : Finset (Vertex m))
  · rw [ite_eq_left he,ite_eq_left he,mul_one]
    rw [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · rfl
    · exact (balanced_at hx).symm
  rw [ite_eq_right he,ite_eq_right he,mul_zero]

/-- A single coherent accepting direction is enough for arbitrary pairs,
including two red vertices in different color classes. -/
theorem pair_direction (hab : a ≠ b) : OneMarkedDirection {a,b} := by
  have hz : indicator {a,b} ∈ balanced a b := same_two a b hab
  refine ⟨balanced a b,?_,hz,?_,?_⟩
  · intro n
    rw [whole_power]
    simp [whole,ind_at]
  · intro u hu i hi j hj
    have he := balanced_at hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | rfl | exact he | exact he.symm
  · intro γ v hv
    have he : op (generator {a,b} γ) v = (-(γ:ℂ)) • op (adjacency m) v -
        op (oracle {a,b}) v := by simp only [generator,map_sub,map_smul]; rfl
    rw [he,balanced_oracle hv]
    exact (balanced a b).sub_mem ((balanced a b).smul_mem _ (balanced_step hv))
      ((balanced a b).smul_mem _ hz)

/-- Formulation using just the accepted vertex count. -/
theorem two_by_count {F : Finset (Vertex m)} (hc : F.card = 2) : OneMarkedDirection F := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
  exact pair_direction hab

end Qatlib.Papers.WongMultimark16.Search.Physical
