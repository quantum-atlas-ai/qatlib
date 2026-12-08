/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Armillary26.Instances.Stations101
public import Qatlib.Papers.Armillary26.Instances.Stations137
public import Qatlib.Papers.Armillary26.Instances.Stations181

/-!
# Checks and physical positions of the three representative routed codes

[ZhangArmillary2026], Supplementary Information, Tables S1–S4 and (S5),
uses the static and time-ordered matrices of the same matching schedule.
The certified source pairings yield CSS compatibility and ordered cancellation
for all three instances. The encoded counts below are lower bounds from the
check dependencies. No exact-rank assumption enters them.
-/

@[expose] public section

set_option autoImplicit false
open Qatlib.Papers.Armillary26.Instances
open Qatlib.Papers.Armillary26.RoutingModel
open Qatlib.Papers.Armillary26.Pairing
open Qatlib.Concepts.CodeCert.PermBlocks
open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open scoped Matrix

namespace Qatlib.Papers.Armillary26.Instances

/-- The three concrete rows of the parameter table. -/
inductive Representative
  | stations101 | stations137 | stations181
  deriving DecidableEq

/-- The number of stations in each representative route. -/
def stationCount : Representative → ℕ
  | .stations101 => 101
  | .stations137 => 137
  | .stations181 => 181

/-- The number of simultaneous channels per station. -/
def channelCount : Representative → ℕ
  | .stations101 | .stations137 => 3
  | .stations181 => 4

instance (a : Representative) : NeZero (stationCount a) :=
  ⟨by cases a <;> decide⟩

/-- Table S1's data-register sizes in row order. -/
def dataLength : Representative → ℕ
  | .stations101 => 3636
  | .stations137 => 4932
  | .stations181 => 8688

/-- The numeric logical-qubit targets listed in Table S1. -/
def listedLogical : Representative → ℕ
  | .stations101 => 1822
  | .stations137 => 2470
  | .stations181 => 4348

/-- Concrete route parameters for the selected row. -/
def sourceRoute (a : Representative) : ArmParam (stationCount a) (channelCount a) :=
  match a with
  | .stations101 => route101
  | .stations137 => route137
  | .stations181 => route181

/-- Retained X-check group labels in their original order. -/
def sourceX : Representative → Fin 3 → Fin 12
  | .stations101 => xGroups101
  | .stations137 => xGroups137
  | .stations181 => xGroups181

/-- Retained Z-check group labels in their original order. -/
def sourceZ : Representative → Fin 3 → Fin 12
  | .stations101 => zGroups101
  | .stations137 => zGroups137
  | .stations181 => zGroups181

/-- The certified cancelling partner for each retained row pair and data block. -/
def sourcePair : Representative → Fin 3 → Fin 3 → Fin 12 → Fin 12
  | .stations101 => pair101
  | .stations137 => pair137
  | .stations181 => pair181

/-- Every selected row of Table S1 satisfies the source channel, station and visit-order
conditions with its own matching and retained groups. -/
theorem source_route_pairing (a : Representative) :
    ShiftPair (sourceRoute a) (sourceX a) (sourceZ a) (sourcePair a) := by
  cases a
  · exact route101_paired
  · exact route137_paired
  · exact route181_paired

/-- The concrete CSS code with check matrices computed from the selected physical route. -/
def instanceCode (a : Representative) :=
  routeCode (sourceRoute a) (sourceX a) (sourceZ a) (sourcePair a) (source_route_pairing a)

/-- The same routed matrices obey static and ordered cancellation. The rank upper bounds
imply the listed lower bounds on the encoded qubits and a strict rate above one half. -/
theorem representative_checks_and_rate (a : Representative) :
    (instanceCode a).hX * (instanceCode a).hZᵀ = 0 ∧
      listedLogical a ≤ (instanceCode a).encodedQubits ∧
      (1/2 : ℚ) < ((instanceCode a).encodedQubits : ℚ) / dataLength a ∧
      ordC (steps (sourceX a) (fun x => armEff (sourceRoute a) (sourceX a x)))
        (steps (sourceZ a) (fun z => armEff (sourceRoute a) (sourceZ a z))) = 0 := by
  have h := route_shift_pair (sourceRoute a) (sourceX a) (sourceZ a) (sourcePair a)
    (source_route_pairing a)
  have hk : 6 * Fintype.card (ZMod (stationCount a) × Fin (channelCount a)) + 4 = listedLogical a := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_zmod, Nat.card_fin]
    cases a <;> decide
  have hn : 12 * Fintype.card (ZMod (stationCount a) × Fin (channelCount a)) = dataLength a := by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_zmod, Nat.card_fin]
    cases a <;> decide
  simpa only [hk, hn, instanceCode] using h

/-- Decoding the physically routed coordinates gives exactly two rails with twelve
groups per rail, the listed station count, and the listed channel count. -/
def physicalRegisterEquiv (a : Representative) :
    Pos (toRoute (sourceRoute a)) ≃
      Bool × ZMod 12 × ZMod (stationCount a) × Fin (channelCount a) where
  toFun u := (u.rail, u.col, u.sta, u.chan)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real routing register has twice the size of the data register in every instance. -/
theorem physical_register_count (a : Representative) :
    Nat.card (Pos (toRoute (sourceRoute a))) = 2 * dataLength a := by
  rw [Nat.card_congr (physicalRegisterEquiv a)]
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  simp only [Nat.card_prod, Nat.card_zmod, Nat.card_fin, hbool]
  cases a <;> decide


/-- The source ordering of the data columns is a bijection onto the full linear register. -/
def dataColumnEquiv (a : Representative) :
    (Fin 12 × (ZMod (stationCount a) × Fin (channelCount a))) ≃
      Fin (12 * (stationCount a * channelCount a)) :=
  ((Equiv.refl (Fin 12)).prodCongr
    ((((ZMod.finEquiv (stationCount a)).symm.toEquiv).prodCongr
      (Equiv.refl (Fin (channelCount a)))).trans finProdFinEquiv)).trans finProdFinEquiv

/-- The zero-based linear data index is b(qp)+qi+j, as specified after Table S1. -/
theorem data_column_index (a : Representative) (b : Fin 12) (i : ZMod (stationCount a))
    (j : Fin (channelCount a)) :
    (dataColumnEquiv a (b,i,j)).val = b.val * (channelCount a * stationCount a) +
      channelCount a * i.val + j.val := by
  cases a <;> change j.val + _ * i.val + _ * b.val = _ <;> ac_rfl

/-- Every retained X or Z check has twelve incident data coordinates, and every data
coordinate is in three rows of each check matrix. -/
theorem representative_check_weights (a : Representative) :
    (∀ r, matRowWt (instanceCode a).hX r = 12 ∧ matRowWt (instanceCode a).hZ r = 12) ∧
    ∀ v, matColWt (instanceCode a).hX v = 3 ∧ matColWt (instanceCode a).hZ v = 3 := by
  constructor
  · rintro ⟨g,p⟩
    constructor
    · exact (permBlocks_rwt (K := ZMod 2) (fun x => armEff (sourceRoute a) (sourceX a x)) g p).trans (Fintype.card_fin _)
    · exact (permBlocks_rwt (K := ZMod 2) (fun z => armEff (sourceRoute a) (sourceZ a z)) g p).trans (Fintype.card_fin _)
  · rintro ⟨b,p⟩
    constructor
    · exact (permBlocks_cwt (K := ZMod 2) (fun x => armEff (sourceRoute a) (sourceX a x)) b p).trans (Fintype.card_fin _)
    · exact (permBlocks_cwt (K := ZMod 2) (fun z => armEff (sourceRoute a) (sourceZ a z)) b p).trans (Fintype.card_fin _)

end Qatlib.Papers.Armillary26.Instances
