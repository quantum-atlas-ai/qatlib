/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BlackBoxHam09.MainResults.Model.BlackBoxHamModel
import Qatlib.Concepts.Circuit.Words.CircuitLang.WirePerm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype

/-!
# The in-place sparse position oracle

[BerryChilds2012], §II.A Eq. (3), uses a coherent in-place lookup of the
positions of a column's nonzero entries. Each column's ordered support extends
to a row permutation, so the padding addresses are distinct and have zero
entries. Copying the input slot to an initially blank register with a fixed
gate gives the out-of-place lookup using one such query.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.BlackBoxHam09.MainResults

open Qatlib.Papers.BlackBoxHam09.MainResults.Model
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.WirePerm (permBijKet permBijUni)

/-- The support of a physical column, using the matrix's first index for the row. -/
def columnSupport {m : ℕ} (H : Ham (Fin m)) (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun r => H.mat r j ≠ 0

/-- The public sparsity promise counts the other index. Hermiticity
identifies it with the physical column support used by the source lookup. -/
theorem column_support_card_le {m d : ℕ} (H : Ham (Fin m)) (hSparse : IsColumnSparse H d)
    (j : Fin m) : (columnSupport H j).card ≤ d := by
  have he : columnSupport H j = Finset.univ.filter (fun r => H.mat j r ≠ 0) := by
    ext r
    simp [columnSupport, ← H.herm.apply j r]
  rw [he]
  exact hSparse j

/-- The increasing list of positions of the actual nonzero entries occupies
the first slots. Every remaining slot of the full permutation names a zero. -/
theorem sparse_column_permutation {m : ℕ} (H : Ham (Fin m)) (j : Fin m) :
    let S := columnSupport H j
    ∃ σ : Equiv.Perm (Fin m),
      (∀ k : Fin S.card, σ (Fin.castLE (show S.card ≤ m from by simpa using Finset.card_le_univ S) k) = (S.orderIsoOfFin rfl k).val) ∧
      (∀ k : Fin m, S.card ≤ k.val → H.mat (σ k) j = 0) := by
  dsimp only
  let S := columnSupport H j
  let a : Fin S.card → Fin m := Fin.castLE (show S.card ≤ m from by simpa using Finset.card_le_univ S)
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let z : Fin S.card → Fin m := Subtype.val ∘ e
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a z
    (Fin.castLE_injective _) (Subtype.val_injective.comp e.injective)
  refine ⟨σ, hσ, ?_⟩
  intro k hk
  by_contra hz
  have hm : σ k ∈ S := by
    simp [S, columnSupport, hz]
  obtain ⟨i, hi⟩ := e.surjective ⟨σ k, hm⟩
  have he : a i = k := σ.injective ((hσ i).trans (congrArg Subtype.val hi))
  have hv : (i : ℕ) = k.val := congrArg Fin.val he
  exact (Nat.not_lt_of_ge (hv.symm ▸ hk)) i.isLt

/-- The reversible position operation preserves the column and the value register. -/
def locationPerm {m L : ℕ} (order : Fin m → Equiv.Perm (Fin m)) :
    Equiv.Perm (Register (Fin m) L) where
  toFun p := (p.1, order p.1 p.2.1, p.2.2)
  invFun p := (p.1, (order p.1).symm p.2.1, p.2.2)
  left_inv := by rintro ⟨j, k, b⟩; simp
  right_inv := by rintro ⟨j, r, b⟩; simp

/-- The in-place matrix oracle of Eq. (3), extended to every index and value word. -/
def locationOracle {m L : ℕ} (order : Fin m → Equiv.Perm (Fin m)) :
    Matrix (Register (Fin m) L) (Register (Fin m) L) ℂ :=
  permMatrix (locationPerm order)

/-- The full in-place lookup is a unitary operation. -/
theorem location_oracle_unitary {m L : ℕ} (order : Fin m → Equiv.Perm (Fin m)) :
    locationOracle (L := L) order ∈ Matrix.unitaryGroup (Register (Fin m) L) ℂ :=
  permBijUni (locationPerm order)

/-- On a basis state, the actual position gate updates only the second register. -/
theorem location_oracle_apply {m L : ℕ} (order : Fin m → Equiv.Perm (Fin m))
    (j k : Fin m) (b : Reg L) :
    ApplyGate (locationOracle order) (Ket (j, k, b)) = Ket (j, order j k, b) :=
  permBijKet (locationPerm order) (j, k, b)

/-- The queried slots can name the entire column support followed by distinct
zero positions. The same family defines one unitary in-place gate on all columns. -/
theorem exists_sparse_location_oracle {m d : ℕ} (H : Ham (Fin m))
    (hSparse : IsColumnSparse H d) (hd : d ≤ m) (L : ℕ) :
    ∃ order : Fin m → Equiv.Perm (Fin m),
      locationOracle (L := L) order ∈ Matrix.unitaryGroup (Register (Fin m) L) ℂ ∧
      (∀ j r : Fin m, H.mat r j ≠ 0 → ∃ k : Fin d, order j (Fin.castLE hd k) = r) ∧
      (∀ (j : Fin m) (k : Fin d), (columnSupport H j).card ≤ k.val →
        H.mat (order j (Fin.castLE hd k)) j = 0) := by
  let order (j : Fin m) := Classical.choose (sparse_column_permutation H j)
  have horder (j : Fin m) := Classical.choose_spec (sparse_column_permutation H j)
  refine ⟨order, location_oracle_unitary order, ?_, ?_⟩
  · intro j r hr
    let S := columnSupport H j
    have hm : r ∈ S := by simp [S, columnSupport, hr]
    let i := (S.orderIsoOfFin rfl).symm ⟨r, hm⟩
    let k : Fin d := Fin.castLE (column_support_card_le H hSparse j) i
    have hc : Fin.castLE hd k = Fin.castLE (show S.card ≤ m from by simpa using Finset.card_le_univ S) i := by
      apply Fin.ext
      rfl
    refine ⟨k, ?_⟩
    rw [hc, (horder j).1 i]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨r, hm⟩)
  · intro j k hk
    exact (horder j).2 (Fin.castLE hd k) hk

/-- A unitary implementing the exact in-place basis action cannot use the
same address for two slots, even when both slots are padded zero entries. -/
theorem unitary_location_is_injective {m d L : ℕ} (hd : d ≤ m)
    (U : Matrix (Register (Fin m) L) (Register (Fin m) L) ℂ)
    (hu : U ∈ Matrix.unitaryGroup (Register (Fin m) L) ℂ)
    (j : Fin m) (b : Reg L) (f : Fin d → Fin m)
    (hact : ∀ k, ApplyGate U (Ket (j, Fin.castLE hd k, b)) = Ket (j, f k, b)) :
    Function.Injective f := by
  intro k l h
  have hgate : ApplyGate U (Ket (j, Fin.castLE hd k, b)) =
      ApplyGate U (Ket (j, Fin.castLE hd l, b)) := by
    rw [hact k, hact l, h]
  have hk := congrArg (ApplyGate (star U)) hgate
  rw [← applyGate_mul, ← applyGate_mul, Matrix.mem_unitaryGroup_iff'.mp hu,
    applyGate_one, applyGate_one] at hk
  apply Fin.castLE_injective hd
  by_contra hne
  have htrip : (j, Fin.castLE hd k, b) ≠ (j, Fin.castLE hd l, b) :=
    fun ht => hne (congrArg (fun p => p.2.1) ht)
  have hv := congrFun hk (j, Fin.castLE hd k, b)
  simp [Qatlib.Foundations.PureStateMath.Ket, htrip] at hv

/-- A workspace with enough binary words encodes every position injectively. -/
theorem exists_slot_encoding {m L : ℕ} (h : m ≤ 2 ^ L) :
    ∃ encode : Fin m → Reg L, Function.Injective encode := by
  let bits : Reg L ≃ Fin (2 ^ L) := Fintype.equivFinOfCardEq (by simp [Reg])
  exact ⟨bits.symm ∘ Fin.castLE h, bits.symm.injective.comp (Fin.castLE_injective h)⟩

/-- The fixed reversible copy XORs the code of the second register into the
workspace. Its encoding is independent of the column permutation. -/
def copyLocationPerm {m L : ℕ} (encode : Fin m → Reg L) : Equiv.Perm (Register (Fin m) L) :=
  ⟨oraclePerm (fun p => encode p.2), oraclePerm (fun p => encode p.2),
    oraclePerm_involutive _, oraclePerm_involutive _⟩

/-- First copy the slot code and then use one in-place position query. -/
def recordLocationWord {m L : ℕ} (encode : Fin m → Reg L) : Circuit2 (Fin m) L :=
  [Step2.gate (permMatrix (copyLocationPerm encode)), Step2.queryF]

/-- Starting with a blank workspace, the counted circuit outputs the looked-up
position and preserves the input slot as its code, using a single query. -/
theorem record_location_one_query {m L : ℕ} (encode : Fin m → Reg L)
    (order : Fin m → Equiv.Perm (Fin m))
    (OH : Matrix (Register (Fin m) L) (Register (Fin m) L) ℂ) (j k : Fin m) :
    QueryCount2 (recordLocationWord encode) = 1 ∧ IsUnitaryCircuit2 (recordLocationWord encode) ∧
      Run2 OH (locationOracle order) (recordLocationWord encode) (Ket (j, k, fun _ => false)) =
        Ket (j, order j k, encode k) := by
  refine ⟨rfl, ⟨permBijUni (copyLocationPerm encode), trivial⟩, ?_⟩
  change ApplyGate (locationOracle order)
    (ApplyGate (permMatrix (copyLocationPerm encode)) (Ket (j, k, fun _ => false))) = _
  rw [permBijKet]
  have hcopy : copyLocationPerm encode (j, k, fun _ => false) = (j, k, encode k) := by
    have hz : regXor (fun _ => false) (encode k) = encode k := by
      funext i
      simp [regXor]
    change (j, k, regXor (fun _ => false) (encode k)) = _
    rw [hz]
  rw [hcopy, location_oracle_apply]

end Qatlib.Papers.BlackBoxHam09.MainResults
