/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCodeEncoding
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockLocalTerms

@[expose] public section

/-!
# Encoded local descriptions of the physical endpoints

Theorem 3.1 of [AharonovEtAl2007Adiabatic] uses a polynomial-size
description of both Hamiltonians. The endpoint bit lists here decode
to exact sums of local matrix blocks, with the relevant gate coefficients
referenced in the input circuit. The encoding describes the operators
without expanding them on a full computational basis.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Each local block for a generated endpoint term has a basis of at
most 32 states. -/
theorem term_local_basis_card_le {n L : ℕ} (hL : 2 ≤ L) (term : ClockTermCode n L) :
    Fintype.card (LocalClockBasis term.computationWires (term.clockWires hL)) ≤ 32 := by
  simp only [LocalClockBasis, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, ← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (term.wire_count_le_five hL)

/-- The executable address encodings, interpreted over the input gate
table, give exact endpoint Hamiltonians on the physical register.
The term bounds count addresses and their bits. The local matrices
reference the original gate entries. -/
theorem source_encoded_endpoints {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let first := ClockTermCode.initial n L
    let last := ClockTermCode.final (sourceGateWires (L := L) gates)
    let matrix := ClockTermCode.sourceMatrix hL gates
    ClockTermCode.read n L (n + L) (ClockTermCode.encode first) = some (first, []) ∧
      ClockTermCode.read n L (L + n + (L - 1)) (ClockTermCode.encode last) = some (last, []) ∧
      (ClockTermCode.encode first).length ≤ (n + L) * (4 * (n + L + 4)) ∧
      (ClockTermCode.encode last).length ≤ (L + n + (L - 1)) * (4 * (n + L + 4)) ∧
      (first.map matrix).sum = (Hinit n L hL).mat ∧
      (last.map matrix).sum = (sourceFinal n L hL gates).mat ∧
      ∀ a ∈ first ++ last,
        Fintype.card (LocalClockBasis a.computationWires (a.clockWires hL)) ≤ 32 ∧
          embedClockKernel a.computationWires (a.clockWires hL)
            (localClockKernel a.computationWires (a.clockWires hL) (matrix a)) = matrix a := by
  intro first last matrix
  obtain ⟨hFirst, hLast, hLocal⟩ := source_endpoints_local_code hL gates
  refine ⟨?_, ?_, ClockTermCode.initial_bits_length_le hL,
    ClockTermCode.final_bits_length_le (sourceGateWires gates), hFirst, hLast, ?_⟩
  · simpa only [first, ClockTermCode.initial_length hL, List.append_nil] using
      ClockTermCode.read_encode_roundtrip (ClockTermCode.initial n L) []
  · simpa only [last, ClockTermCode.final_length, List.append_nil] using
      ClockTermCode.read_encode_roundtrip (ClockTermCode.final (sourceGateWires (L := L) gates)) []
  · intro a ha
    exact ⟨term_local_basis_card_le hL a, (hLocal a ha).2⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
