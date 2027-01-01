/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedBases
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint error on the two physical cliques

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

/-- The bridge and both degree corrections only contribute at order
m to the power −3/2 on a normalized uniform side. -/
theorem correction_bound (j : Fin m) {d : ℝ} (hd : |d| ≤ 1) (p : Bool) :
    ‖correction j d p‖ ≤ (ρ m)^3*2 := by
  rw [correction,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos (Nat.zero_lt_of_lt j.isLt))]
  apply mul_le_mul_of_nonneg_left _ (by have := rho_pos (Nat.zero_lt_of_lt j.isLt); positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,ket_norm,ket_norm,Complex.norm_real,Real.norm_eq_abs]
  linarith

/-- The marked clique exchanges its amplitude with the marked vertex. -/
theorem left (h : i ≠ j) (hd : |d| ≤ 1) (ht : 0 ≤ t) (he : ρ m*t = Real.pi/2) :
    ‖walk (generator j i d) t (side m false) -
      (phase (center m) t * Complex.I) • ket (false,i)‖ ≤ 2*t*((ρ m)^3*2) := by
  apply exchange (hermitian _ _ _) ht he
  · rw [clique,mark_value,coord,ite_eq_left rfl]
    convert correction_bound j hd false using 2
    abel
  rw [marked h]
  have := rho_pos (Nat.zero_lt_of_lt i.isLt)
  rw [show (center m:ℂ) • ket (false,i) - (ρ m:ℂ) • side m false -
      (center m:ℂ) • ket (false,i) + (ρ m:ℂ) • side m false = 0 by abel, norm_zero]
  positivity

/-- The other clique only acquires a scalar phase, up to its bridge
error for the actual time of the search. -/
theorem right (i j : Fin m) (hd : |d| ≤ 1) (ht : 0 ≤ t) :
    ‖walk (generator j i d) t (side m true) -
      phase (center m) t • side m true‖ ≤ t*((ρ m)^3*2) := by
  apply approximate (hermitian _ _ _) ht
  rw [clique,mark_value,coord]
  simpa using correction_bound j hd true

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
