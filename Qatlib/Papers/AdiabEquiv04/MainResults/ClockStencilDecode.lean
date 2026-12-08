/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCodeEncoding
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCoeffTerms

@[expose] public section

/-!
# Addressed stencils for the explicit endpoint matrices

The two endpoints in [AharonovEtAl2007Adiabatic], Theorem 3.1, share their
penalty terms. The wire compiler places the initial-clock term first and
then the final endpoint list. Pairing each decoded address with its stencil
retains this shared order and resolves the propagation labels in gate order.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults
namespace ClockTermCode

/-- A decoded address, together with the stencil used for its local entries. -/
abbrev AddressedStencil (Gate : Type) (n L : ℕ) :=
  ClockTermCode n L × ClockLocalRecord Gate

/-- Resolve the stencil against the indexed labels of the original circuit. -/
def tagAddress {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (labels : Fin L → Gate)
    (a : ClockTermCode n L) : AddressedStencil Gate n L :=
  (a, (a.coeffLayout hL labels).record)

/-- Recover addresses and attach their stencils, keeping any following bits. -/
def decodeStencils {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (labels : Fin L → Gate)
    (count : ℕ) (stream : List Bool) : Option (List (AddressedStencil Gate n L) × List Bool) :=
  (read n L count stream).map fun (addresses, tail) => (addresses.map (tagAddress hL labels), tail)

/-- Decoding an address list retains all original addresses in order. -/
theorem decode_stencils_roundtrip {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (labels : Fin L → Gate)
    (addresses : List (ClockTermCode n L)) (tail : List Bool) :
    decodeStencils hL labels addresses.length (encode addresses ++ tail) =
      some (addresses.map (tagAddress hL labels), tail) := by
  simp [decodeStencils, read_encode_roundtrip]

/-- The stencil annotation can be removed without losing any wire address or term order. -/
theorem tag_address_fst {Gate : Type} {n L : ℕ} (hL : 2 ≤ L) (labels : Fin L → Gate)
    (addresses : List (ClockTermCode n L)) :
    (addresses.map (tagAddress hL labels)).map Prod.fst = addresses := by
  simp [List.map_map, Function.comp_def, tagAddress]

/-- Every term occupies at least one bit in the shared endpoint encoding. -/
theorem address_count_le_bits {n L : ℕ} (addresses : List (ClockTermCode n L)) :
    addresses.length ≤ (encode addresses).length := by
  induction addresses with
  | nil => simp [encode]
  | cons a rest ih =>
    have ha : 1 ≤ a.bits.length := by
      cases a <;> simp [bits, words, unaryWord]
    simp only [encode, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

end ClockTermCode
end Qatlib.Papers.AdiabEquiv04.MainResults
