/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedResidual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual marked probability at the physical search time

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

/-- Search time in Fig. 6 with N=2m. -/
def time (m : ℕ) := Real.pi / 2 * Real.sqrt m

/-- Ideal output embedded in the entire graph. -/
def output (i : Fin m) (t : ℝ) :=
  (halfSqrt:ℂ) • ((phase (center m) t * Complex.I) • ket (false,i) +
    phase (center m) t • side m true)

/-- The ideal state's marked coordinate has magnitude 1/√2. -/
theorem output_mark (i : Fin m) (t : ℝ) : ‖output i t (false,i)‖ = halfSqrt := by
  simp only [output,PiLp.smul_apply,PiLp.add_apply,ket_at,coord]
  simp [phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos half_scale.1]

/-- Full state bound including interference from the unmarked clique. -/
theorem state_error (h : i ≠ j) (hd : |d| ≤ 1) :
    ‖walk (generator j i d) (time m) (start m) - output i (time m)‖ ≤
      3*Real.pi*(ρ m)^2 := by
  have hm := Nat.zero_lt_of_lt i.isLt
  have ht : 0 ≤ time m := by unfold time; positivity
  have he : ρ m*time m = Real.pi/2 := rho_clock hm
  have ha := left h hd ht he
  have hb := right i j hd ht
  rw [start,map_smul,map_add,output,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos half_scale.1,add_sub_add_comm]
  refine (mul_le_of_le_one_left (norm_nonneg _) half_scale.2).trans ?_
  refine ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq ?_
  linear_combination 6*(ρ m)^2 * he

/-- The same finite error estimate applies with or without the
degree correction of the two endpoints. -/
theorem peak (h : i ≠ j) (hd : |d| ≤ 1) :
    |‖walk (generator j i d) (time m) (start m) (false,i)‖^2 - 1/2| ≤
      6*Real.pi/(m:ℝ) := by
  have hn : ‖walk (generator j i d) (time m) (start m)‖ = 1 :=
    (walk_norm (hermitian j i d) _ _).trans (start_norm (Nat.zero_lt_of_lt i.isLt))
  have he := probability _ hn (output_mark i (time m)) half_scale.2 (state_error h hd)
  rw [halfSqrt_sq,rho_sq] at he
  rw [one_div]
  refine he.trans_eq ?_
  ring

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
