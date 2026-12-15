/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireStateMatch

@[expose] public section

/-!
# Trace-preserving restoration of the source wire layout

The supported normalized basis is embedded into the original
register using the exact wire map. An orthogonal complement outcome
returns the original zero state. The resulting map is completely
positive and preserves trace without postselection.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators Classical
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- The partial isometry restores each supported normalized basis
vector into its corresponding original basis vector. -/
def restoreOp (n : ℕ) (table : List WirePair) :
    Matrix (CompBasis n) (CompBasis (normalize table).1) ℂ := by
  classical
  exact fun x y =>
    if TargetZero n table y then if x = restoreBasis table y then 1 else 0 else 0

/-- A Kraus operator for an unsupported basis outcome resets the
original register to the all-zero configuration. -/
def resetOp (n : ℕ) (table : List WirePair) (k : CompBasis (normalize table).1) :
    Matrix (CompBasis n) (CompBasis (normalize table).1) ℂ := by
  classical
  exact fun x y =>
    if TargetZero n table k then 0 else if x = (fun _ => 0) ∧ y = k then 1 else 0

/-- One restoration operator and one reset operator for each possible
unsupported normalized outcome. -/
def restoreKraus (n : ℕ) (table : List WirePair) :
    Option (CompBasis (normalize table).1) → Matrix (CompBasis n) (CompBasis (normalize table).1) ℂ
  | none => restoreOp n table
  | some k => resetOp n table k

/-- Distinct supported target basis vectors restore to distinct source vectors. -/
private theorem restore_inj {n : ℕ} (table : List WirePair) {x y : CompBasis (normalize table).1}
    (hx : TargetZero n table x) (hy : TargetZero n table y)
    (h : restoreBasis (n := n) table x = restoreBasis (n := n) table y) : x = y := by
  have hh := congrArg (normalizeBasis table) h
  rwa [norm_restore table x hx, norm_restore table y hy] at hh

/-- The restoring operator's Gram matrix is the projection onto the
supported normalized basis. -/
theorem restore_gram (n : ℕ) (table : List WirePair) (i j : CompBasis (normalize table).1) :
    ((restoreOp n table)ᴴ * restoreOp n table) i j =
      if TargetZero n table i ∧ i = j then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : TargetZero n table i
  · rw [Finset.sum_eq_single (restoreBasis (n := n) table i)]
    · by_cases hij : i = j
      · subst j
        simp [Matrix.conjTranspose_apply, restoreOp, hi]
      · by_cases hj : TargetZero n table j
        · have hr : restoreBasis (n := n) table i ≠ restoreBasis (n := n) table j :=
            fun h => hij (restore_inj table hi hj h)
          simp [Matrix.conjTranspose_apply, restoreOp, hi, hj, hij, hr]
        · simp [Matrix.conjTranspose_apply, restoreOp, hi, hj, hij]
    · intro k _ hk
      simp [Matrix.conjTranspose_apply, restoreOp, hi, hk]
    · simp
  · simp [Matrix.conjTranspose_apply, restoreOp, hi]

/-- Each reset operator accounts for exactly its unsupported
normalized basis vector. -/
theorem reset_gram (n : ℕ) (table : List WirePair)
    (k i j : CompBasis (normalize table).1) :
    ((resetOp n table k)ᴴ * resetOp n table k) i j =
      if ¬ TargetZero n table k ∧ i = k ∧ j = k then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases good : TargetZero n table k
  · simp [Matrix.conjTranspose_apply, resetOp, good]
  · rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Fin 2))]
    · by_cases hi : i = k <;> by_cases hj : j = k <;>
        simp [Matrix.conjTranspose_apply, resetOp, good, hi, hj]
    · intro x _ hx
      simp [Matrix.conjTranspose_apply, resetOp, good, hx]
    · simp

/-- The supported projection and all unsupported outcomes exhaust
the normalized register. -/
theorem restore_complete (n : ℕ) (table : List WirePair) :
    (∑ k, (restoreKraus n table k)ᴴ * restoreKraus n table k) = 1 := by
  classical
  rw [Fintype.sum_option]
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, restoreKraus, restore_gram, reset_gram, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · by_cases good : TargetZero n table i <;> simp [good]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · have zeros : ∀ k : CompBasis (normalize table).1, ¬ (i = k ∧ j = k) :=
      fun _ hk => h (hk.1.trans hk.2.symm)
    simp [h, zeros]

/-- The channel restores the original wire layout and supplies zero
on all original idle wires. -/
def restoreMap (n : ℕ) (table : List WirePair) :
    MatrixMap (CompBasis (normalize table).1) (CompBasis n) ℂ :=
  MatrixMap.of_kraus (restoreKraus n table) (restoreKraus n table)

/-- The restoration channel is completely positive. -/
theorem restore_cp (n : ℕ) (table : List WirePair) : (restoreMap n table).IsCompletelyPositive :=
  MatrixMap.of_kraus_isCompletelyPositive (restoreKraus n table)

/-- The restoration channel preserves trace. -/
theorem restore_tp (n : ℕ) (table : List WirePair) : (restoreMap n table).IsTracePreserving :=
  MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ (restore_complete n table)

/-- The exact restoration does not increase the trace norm of a
Hermitian error. -/
theorem restore_contract (n : ℕ) (table : List WirePair)
    {A : Matrix (CompBasis (normalize table).1) (CompBasis (normalize table).1) ℂ}
    (hA : A.IsHermitian) : (restoreMap n table A).traceNorm ≤ A.traceNorm :=
  Qatlib.Concepts.ReferenceError.DensityToRaw.positive_trace_preserving_hermitian_trace_contraction
    (restoreMap n table) (MatrixMap.of_kraus_isPositive (restoreKraus n table)) (restore_tp n table) hA

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
