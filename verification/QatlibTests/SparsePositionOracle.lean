/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BlackBoxHam09.MainResults.SparseLocation

/-! Independent consumer of the padded sparse position oracle and its one-query
out-of-place form in [BerryChilds2012], §II.A Eq. (3). -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.SparsePositionOracle

open Qatlib.Papers.BlackBoxHam09.MainResults.Model
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BlackBoxHam09.MainResults

/-- Given a sparse matrix and enough workspace, one position query produces the
address and preserves the recoverable input slot on every legal basis input. -/
theorem padded_copy_lookup {m d L : ℕ} (H : Ham (Fin m)) (hSparse : IsColumnSparse H d)
    (hd : d ≤ m) (hspace : m ≤ 2 ^ L)
    (OH : Matrix (Register (Fin m) L) (Register (Fin m) L) ℂ) :
    ∃ (order : Fin m → Equiv.Perm (Fin m)) (encode : Fin m → Reg L),
      Function.Injective encode ∧
      locationOracle (L := L) order ∈ Matrix.unitaryGroup (Register (Fin m) L) ℂ ∧
      (∀ j r : Fin m, H.mat r j ≠ 0 → ∃ k : Fin d, order j (Fin.castLE hd k) = r) ∧
      (∀ (j : Fin m) (k : Fin d), (columnSupport H j).card ≤ k.val →
        H.mat (order j (Fin.castLE hd k)) j = 0) ∧
      QueryCount2 (recordLocationWord encode) = 1 ∧
      (∀ (j : Fin m) (k : Fin d),
        Run2 OH (locationOracle order) (recordLocationWord encode)
          (Ket (j, Fin.castLE hd k, fun _ => false)) =
          Ket (j, order j (Fin.castLE hd k), encode (Fin.castLE hd k))) := by
  obtain ⟨order, hu, hcover, hzero⟩ := exists_sparse_location_oracle H hSparse hd L
  obtain ⟨encode, henc⟩ := exists_slot_encoding hspace
  exact ⟨order, encode, henc, hu, hcover, hzero, rfl, fun j k =>
    (record_location_one_query encode order OH j (Fin.castLE hd k)).2.2⟩

end QatlibTests.SparsePositionOracle
