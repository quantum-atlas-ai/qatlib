/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Interior
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized symplectic algebra on the physical number core
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


variable {m D : ℕ} {v : State}

/-- The bracket of two scaled operators on the common number space. -/
theorem scaled_bracket (a b : ℂ) (X Y : Op D) (z : State) :
    lift (pfComm (a • X) (b • Y)) z = (a*b) • lift (pfComm X Y) z := by
  have h : pfComm (a • X) (b • Y) = (a*b) • pfComm X Y := by
    simp only [pfComm,mul_smul_comm,smul_mul_assoc,smul_sub,mul_smul]
    rw [smul_comm b a]
  rw [h,lift_smul]

/-- The potential-kinetic bracket is twice the mixed direction
with the chosen generator normalization. -/
theorem bracket_PK (hv : Low m v) (hd : m+3 ≤ D) :
    lift (pfComm (potential D) (kinetic D)) v = (2:ℂ) • lift (mixed D) v := by
  rw [potential,kinetic,scaled_bracket,square_interior hv hd,mixed,lift_smul,
    smul_smul,smul_smul]
  congr 1
  linear_combination -1/4 * Complex.I_sq

/-- The potential-mixed bracket is the potential direction itself. -/
theorem bracket_PM (hv : Low m v) (hd : m+3 ≤ D) :
    lift (pfComm (potential D) (mixed D)) v = lift (potential D) v := by
  rw [potential,mixed,scaled_bracket,position_interior hv hd,lift_smul,smul_smul]
  congr 1
  ring

/-- The kinetic-mixed bracket is the negative kinetic direction. -/
theorem bracket_KM (hv : Low m v) (hd : m+3 ≤ D) :
    lift (pfComm (kinetic D) (mixed D)) v = -lift (kinetic D) v := by
  rw [kinetic,mixed,scaled_bracket,momentum_interior hv hd,lift_smul,smul_smul,← neg_smul]
  congr 1
  ring

/-- The three operators needed to close the two active directions
away from the highest number levels. -/
def directions (D : ℕ) : List (Op D) := [potential D,kinetic D,mixed D]

/-- Low states see a height at most m+2 for all three directions,
uniformly as the enclosing dimension tends to infinity. -/
theorem direction_action (hv : Low m v) (hn : ‖v‖ ≤ 1) (hd : m+2 ≤ D)
    {X : Op D} (hx : X ∈ directions D) : ‖lift X v‖ ≤ (m:ℝ)+2 := by
  simp only [directions,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact action_norm local_potential potential_norm hv hn hd
  · exact action_norm local_kinetic kinetic_norm hv hn hd
  exact action_norm local_mixed mixed_norm hv hn hd

/-- Commuting an active generator with a closing direction returns
a scalar multiple of a single basis direction on the whole interior. -/
theorem bracket_rule {X Y : Op D} (hx : X ∈ oscillatorGenerators D)
    (hy : Y ∈ directions D) :
    ∃ Z ∈ directions D, ∃ c : ℂ, ‖c‖ ≤ 2 ∧
      ∀ {n : ℕ} {z : State}, Low n z → n+3 ≤ D →
        lift (pfComm X Y) z = c • lift Z z := by
  have hself (T : Op D) (z : State) : lift (pfComm T T) z = 0 := by
    simp [pfComm,lift_eq]
  have hr : pfComm (kinetic D) (potential D) = -pfComm (potential D) (kinetic D) := by
    rw [pfComm,pfComm,neg_sub]
  simp only [generators,directions,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact ⟨potential D,by simp [directions],0,by norm_num,fun _ _ => by rw [hself,zero_smul]⟩
  · exact ⟨mixed D,by simp [directions],2,by norm_num,fun h d => bracket_PK h d⟩
  · exact ⟨potential D,by simp [directions],1,by norm_num,
      fun h d => by rw [one_smul,bracket_PM h d]⟩
  · exact ⟨mixed D,by simp [directions],-2,by norm_num,
      fun h d => by rw [hr,lift_neg,bracket_PK h d,neg_smul]⟩
  · exact ⟨kinetic D,by simp [directions],0,by norm_num,fun _ _ => by rw [hself,zero_smul]⟩
  exact ⟨kinetic D,by simp [directions],-1,by norm_num,
    fun h d => by rw [neg_smul,one_smul,bracket_KM h d]⟩

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
