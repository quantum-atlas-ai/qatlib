/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CoherentLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating the current output wire without adding a new flag

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

/-- All other history bits represented by a string with the current bit cleared. -/
abbrev Others (i : Fin q) := {w : Flags q // w i = false}

/-- Reinsert the output wire at its original position. -/
def place (i : Fin q) (x : (Others i × I) × Bool) : Flags q × I :=
  (Function.update x.1.1.val i x.2, x.1.2)

/-- Extract the current bit from the history and preserve all other bits. -/
def extract (i : Fin q) (x : Flags q × I) : (Others i × I) × Bool :=
  ((⟨Function.update x.1 i false,by simp⟩,x.2),x.1 i)

/-- This is a wire permutation with a specified inverse on the entire basis. -/
def wire (i : Fin q) : ((Others i × I) × Bool) ≃ (Flags q × I) where
  toFun := place i
  invFun := extract i
  left_inv := by
    rintro ⟨⟨⟨w,hw⟩,x⟩,b⟩
    simp [extract,place,← hw]
  right_inv := by
    rintro ⟨w,x⟩
    simp [extract,place]

/-- Change the output bit without changing the condition for a probe. -/
theorem clear_update (i : Fin q) (w : Flags q) (b : Bool) :
    clear i (Function.update w i b) ↔ clear i w := by
  unfold clear
  constructor <;> intro h j hj <;>
    simpa [Function.update_of_ne hj.ne] using h j hj

/-- Wire action without the history condition factored into the oracle. -/
theorem write_output (i : Fin q) (w : Flags q) (b : Bool) :
    (flags q).write i (Function.update w i b) =
      Function.update w i (if clear i w then !b else b) := by
  change toggleAt i _ = _
  by_cases h : clear i w <;> simp [toggleAt,clear_update,h,flipAt]

/-- The control is independent of the extracted answer. -/
def running (i : Fin q) (y : Others i × I) : Bool := decide (clear i y.1.val)

/-- A wire relabelling identifies the full-history oracle with a conventional
controlled bit flip. There is no promise about the current bit here. -/
theorem rewritten (i : Fin q) (M : I → Bool) (x : (Others i × I) × Bool) :
    move (flags q) i M (wire i x) =
      wire i (toggle (fun y => running i y && M y.2) x) := by
  rcases x with ⟨⟨w,a⟩,b⟩
  cases h : M a <;> by_cases e : clear i w.val <;>
    simp [wire,place,move,write_output,toggle,running,h,e]

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
