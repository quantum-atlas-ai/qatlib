/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BivarHidPoly13.MainResults.SourceTheorem3

@[expose] public section

/-! Parameter identifiability for [arXiv:1305.1543v2](https://arxiv.org/abs/1305.1543v2),
Equation (6) and Theorem 3. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.BivarHidPoly13.MainResults

namespace Qatlib.Papers.BivarHidPoly13.MainResults

/-- The coefficient table allowed by Equation (6) can give identical
level-set labels for distinct parameters and for every offset. -/
theorem source_parameter_collision (F : Type*) [Field F] :
    ∃ (a : Fin 1 → Fin 1 → Fin 1 → F) (v v' : Fin 1 → F),
      v ≠ v' ∧ ∀ w (x : F),
        (w + vectorHiddenPoly 1 1 1 a v x, x) =
          (w + vectorHiddenPoly 1 1 1 a v' x, x) := by
  refine ⟨fun _ _ _ => 0, 0, 1, ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrFun h 0)
  · intro w x
    have hpoly : vectorHiddenPoly 1 1 1 (fun _ _ _ => (0 : F)) 0 x =
        vectorHiddenPoly 1 1 1 (fun _ _ _ => (0 : F)) 1 x := by
      funext i
      simp [vectorHiddenPoly]
    rw [hpoly]

end Qatlib.Papers.BivarHidPoly13.MainResults
