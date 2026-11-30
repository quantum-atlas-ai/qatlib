/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CheatSheet15.MainResults.DeterministicBounds

/-!
# A cheat-sheet consumer with four cells

The outer function reads one Boolean bit. The verifier reads an independently
supplied claimed value and an enable bit, so both outer values have valid
certificates and a blank certificate fails. The complexity bounds are checked
with two outer copies and four addressable cells.
-/

set_option autoImplicit false

namespace CheatSheetDeterministicRegression

open Qatlib.Papers.CheatSheet15.BornBaseline
open Qatlib.Papers.CheatSheet15.MainResults.SourceModel
open Qatlib.Papers.CheatSheet15

/-- The outer Boolean function that returns its sole input bit. -/
private def bitFunction : PartialBitFun (Fin 1) := PartialBitFun.total fun x => x 0

/-- Check the claimed value and require that the certificate be enabled. -/
private def bitVerifier (x : Fin 1 → Bool) (y : Fin 2 → Bool) : Bool :=
  (y 0 == x 0) && y 1

/-- Every input to the one-bit function has an enabled certificate for its value. -/
private theorem bit_verifier_certifying : IsCertifyingFun 1 2 (by decide) bitFunction bitVerifier := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy
    refine ⟨Set.mem_univ x, ?_⟩
    have he : y 0 = x 0 := by
      simpa [bitVerifier] using (Bool.and_eq_true_iff.mp hy).1
    rw [bitFunction.totalize_of_mem (Set.mem_univ x)]
    exact he
  · intro x _
    refine ⟨fun j => if j = 0 then x 0 else true, ?_⟩
    simp [bitVerifier]
  · intro x
    simp [bitVerifier]

/-- An enabled certificate can certify a false input, and the same claim fails on true. -/
private theorem bit_verifier_distinguishes :
    bitVerifier (fun _ => false) (fun j => j == 1) = true ∧
      bitVerifier (fun _ => true) (fun j => j == 1) = false := by decide

/-- The two-copy cheat sheet of the one-bit function. -/
private noncomputable def sheet : PartialBitFun (CheatSheetIndex 2 1 2) :=
  PartialBitFun.total (cheatSheet (c := 2) (by decide) bitFunction bitVerifier)

/-- The two-stage evaluation uses at most twice the combined query budget. -/
example : D sheet ≤ 2 * (D bitFunction + D (verifierFunction bitVerifier)) :=
  deterministic_cheat_sheet_upper (by decide) bitFunction bitVerifier bit_verifier_certifying

/-- One block remains free when reducing the verifier to the two-copy sheet. -/
example : D (verifierFunction bitVerifier) ≤ D sheet :=
  deterministic_verifier_le_cheat_sheet (0 : Fin 2) (by decide) bitFunction bitVerifier
    ⟨fun _ => false, fun j => j == 1, bit_verifier_distinguishes.1⟩

/-- Accepting verifier certificates bound the certificate size of the input-bit function. -/
example : C bitFunction ≤ C1 (verifierFunction bitVerifier) :=
  certificate_le_accepting_verifier (by decide) bitFunction bitVerifier bit_verifier_certifying

/-- The exact-degree bound includes both verifier factors and both address literals. -/
example : deg sheet ≤ 2 * (deg (verifierFunction bitVerifier) + 1) :=
  exact_degree_cheat_sheet_upper (by decide) bitFunction bitVerifier bit_verifier_certifying

end CheatSheetDeterministicRegression
