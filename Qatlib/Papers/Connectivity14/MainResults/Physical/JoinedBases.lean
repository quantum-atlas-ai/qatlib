/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact marked-vertex and two clique equations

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

/-- The oracle is away from the bridge in Fig. 2. -/
theorem bridge_off (h : i ≠ j) :
    op (bridge j) (ket (false,i)) = 0 ∧ op (extra j) (ket (false,i)) = 0 := by
  constructor
  · ext ⟨p,l⟩
    rw [bridge_action]
    simp [ket_at,Ne.symm h]
  · ext ⟨p,l⟩
    rw [extra_action]
    simp [ket_at,Ne.symm h]

/-- Separate the full matrix action into its four physical parts. -/
theorem separate (j i : Fin m) (q : ℝ) (v : Vec m) :
    op (generator j i q) v =
      -((ρ m:ℂ)^2) • (op (block m) v - v + op (bridge j) v - (q:ℂ) • op (extra j) v)
        - op (mark (false,i)) v := by
  simp only [generator,adjacency,map_sub,map_add,map_smul,map_one]
  rfl

/-- The common diagonal energy of the two uncoupled cliques. -/
def center (m : ℕ) := (ρ m)^2-1

/-- On a nonbridge marked vertex the exchange equation is exact. -/
theorem marked (h : i ≠ j) (q : ℝ) :
    op (generator j i q) (ket (false,i)) =
      (center m:ℂ) • ket (false,i) - (ρ m:ℂ) • side m false := by
  rw [separate,(bridge_off h).1,(bridge_off h).2,mark_ket,← block_basis m false i]
  unfold center
  push_cast
  module

/-- The unwanted endpoint vector. -/
def correction (j : Fin m) (q : ℝ) (p : Bool) :=
  (ρ m:ℂ)^3 • ((q:ℂ) • ket (p,j) - ket (!p,j))

/-- The only residual in the clique relation is the bridge, including
the degree correction when q=1. -/
theorem clique (j i : Fin m) (q : ℝ) (p : Bool) :
    op (generator j i q) (side m p) =
      (center m:ℂ) • side m p - op (mark (false,i)) (side m p) + correction j q p := by
  rw [separate,block_side,bridge_side,extra_side]
  have hw : (ρ m:ℂ)^2 • ((m:ℂ) • side m p) = side m p := by
    rw [smul_smul,mul_comm,rho_complex (Nat.zero_lt_of_lt i.isLt),one_smul]
  rw [neg_smul,smul_sub,smul_add,smul_sub,hw]
  unfold center correction
  push_cast
  module

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
