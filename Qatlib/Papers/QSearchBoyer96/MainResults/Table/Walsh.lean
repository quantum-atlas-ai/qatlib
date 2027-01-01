/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Search
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.Gate.Section6SourceGateSubgoal
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Walsh sign convention and its lookup implementation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.SearchStopping.GateCore

/-- Section 6 flips the zero word. The reflection used for diffusion
fixes it and flips the perpendicular subspace instead. -/
theorem zero_sign (n : ℕ) :
    SourceZeroReflect (Ket (ZeroStr n)) = -ZeroPhaseReflection n := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases he : i = ZeroStr n <;>
      norm_num [SourceZeroReflect,outerProduct,Ket,ZeroPhaseReflection,he]
  · have hf : i ≠ ZeroStr n ∨ j ≠ ZeroStr n := by
      by_cases hi : i = ZeroStr n
      · exact Or.inr (fun hj => h (hi.trans hj.symm))
      exact Or.inl hi
    rcases hf with ha|ha <;>
      simp [SourceZeroReflect,outerProduct,Ket,ZeroPhaseReflection,h,ha]

/-- In the Walsh basis the literal signed block of Section 6 agrees
with the iteration as a circuit word. In particular the sign is retained
when the controlled iteration is used for counting. -/
theorem walsh_step (n : ℕ) :
    GroverStep (Reg n) = [Step.query,
      Step.gate (-(HadamardN n * SourceZeroReflect (Ket (ZeroStr n)) * HadamardN n))] := by
  rw [GroverStep,zero_sign,mul_neg,neg_mul,neg_neg,diffusion_eq_hadamardN_zeroPhaseReflection]

/-- Reading and erasing the row for every Walsh step gives the same
lookup word used by the measured search, for every iteration count. -/
theorem walsh_search (n : ℕ) {b : ℕ} (v : BitVec b) (j : ℕ) :
    search (Reg n) v j =
      compile (fun (_ : Reg n) w => decide (w = v)) (RepeatCircuit
        [Step.query,Step.gate (-(HadamardN n *
          SourceZeroReflect (Ket (ZeroStr n)) * HadamardN n))] j) := by
  rw [search,GroverCircuit,walsh_step]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
