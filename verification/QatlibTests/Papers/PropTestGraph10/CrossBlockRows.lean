/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PropTestGraph10.MainResults.Model.Distribution
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # A positive even-block execution admitted by the old sampler

The fixed source draws every matching inside each partition block.
The old PMlSample has no such constraint. The concrete four-vertex,
two-block, one-matching execution below crosses between its two even
blocks. This diagnoses a source-model mismatch on valid positive sizes.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QatlibTests.Papers.PropTestGraph10.CrossBlockRows
open Qatlib.Papers.PropTestGraph10.MainResults.Model

/-- Two equal actual blocks and a fixed-point-free matching joining the blocks. -/
def crossing : PMlSample 4 4 2 1 := by
  let blocks : Fin 4 → Fin 2 := ![0,0,1,1]
  let pairs : Fin 4 → Fin 4 := ![2,3,0,1]
  refine ⟨(blocks, ((fun _ => pairs), id)), ?_, ?_, ?_, Function.injective_id⟩
  · intro j
    fin_cases j <;> decide +revert
  · intro j x
    fin_cases x <;> rfl
  · intro j x
    fin_cases x <;> decide +revert

/-- The actual sampler fields permit a matching edge whose two endpoints have different block labels. -/
theorem crosses : crossing.blockOf (crossing.matchings 0 0) ≠ crossing.blockOf 0 := by
  decide

/-- Both actual blocks have the source's valid even cardinality two. -/
theorem evenBlocks (j : Fin 2) :
    (Finset.univ.filter (fun v : Fin 4 => crossing.blockOf v=j)).card=2 :=
  crossing.block_card j

end QatlibTests.Papers.PropTestGraph10.CrossBlockRows
