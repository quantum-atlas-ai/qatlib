/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Dynamics.OpenSystems.MemoryKernel.TransferTensorSim
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.Basic

/-!
# Dense storage of transfer tensors

[TransTensor14], Eq. (2) and the scaling comparison on p. 3.
An input or output operator coordinate is an ordered pair of Hilbert-space
indices. The dense transfer representation retains K maps between these
operator coordinates. The comparison path tensor retains K+1 pairs of
path indices. Storage is measured in scalar entries.
-/

@[expose] public section

namespace Qatlib.Papers.TransTensor14.DenseStorage

/-- Row and column of a density-matrix coordinate. -/
abbrev OperatorIndex (d : ℕ) := Fin d × Fin d

/-- The dense coordinates of K transfer maps on a d-dimensional Hilbert space. -/
abbrev TransferTables (d k : ℕ) (R : Type) :=
  Fin k → Matrix (OperatorIndex d) (OperatorIndex d) R

/-- Evaluate the transfer recurrence at lags 1 through K in the operator-coordinate basis. -/
def storeTransfer {d k : ℕ} {R : Type} [CommRing R]
    (maps : ℕ → Matrix (OperatorIndex d) (OperatorIndex d) R) : TransferTables d k R :=
  fun lag => Qatlib.Concepts.MemoryKernel.TransferTensorSim.transferTensor maps (lag.val + 1)

/-- A scalar's address in the dense bank of transfer maps. -/
abbrev TransferIndex (d k : ℕ) := Fin k × OperatorIndex d × OperatorIndex d

/-- A scalar's address in the QUAPI path tensor, with ket and bra at each time. -/
abbrev PathIndex (d k : ℕ) := Fin (k + 1) → OperatorIndex d

/-- A dense transfer bank is equivalent to a vector indexed by its scalar addresses. -/
def flattenTables (d k : ℕ) (R : Type) :
    TransferTables d k R ≃ (TransferIndex d k → R) where
  toFun T a := T a.1 a.2.1 a.2.2
  invFun v t i j := v (t, i, j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The source's transfer-bank and path-tensor storage counts. -/
theorem dense_storage_counts (d k : ℕ) :
    Fintype.card (TransferIndex d k) = k * d ^ 4 ∧
    Fintype.card (PathIndex d k) = d ^ (2 * (k + 1)) := by
  simp [OperatorIndex, pow_mul, pow_succ, Nat.mul_assoc]

/-- Increasing the retained memory by one adds one map to the dense transfer bank. -/
theorem transfer_storage_step (d k : ℕ) :
    Fintype.card (TransferIndex d (k + 1)) =
      Fintype.card (TransferIndex d k) + d ^ 4 := by
  rw [(dense_storage_counts d (k + 1)).1, (dense_storage_counts d k).1, Nat.add_mul, one_mul]

/-- Increasing the retained memory by one multiplies dense path storage by d squared. -/
theorem path_storage_step (d k : ℕ) :
    Fintype.card (PathIndex d (k + 1)) = Fintype.card (PathIndex d k) * d ^ 2 := by
  rw [(dense_storage_counts d (k + 1)).2, (dense_storage_counts d k).2]
  rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]

end Qatlib.Papers.TransTensor14.DenseStorage
