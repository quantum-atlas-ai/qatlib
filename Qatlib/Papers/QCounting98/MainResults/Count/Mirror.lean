/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.FoldedEstimate
public import Qatlib.Concepts.Linear.Spectrum.SpectralReadout.OffGridPhaseReadout

@[expose] public section

/-!
# Fourier sign reversal acts by a permutation that preserves the folded frequency
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

variable {P : ℕ}

/-- Negation modulo the phase grid, including the zero label. -/
def mirror (z : Fin P) : Fin P :=
  ⟨if z.val = 0 then 0 else P - z.val, by split <;> omega⟩

/-- Fourier sign reversal permutes all labels, including coincident peaks. -/
theorem mirror_involution (P : ℕ) : Function.Involutive (mirror (P := P)) := by
  intro z
  apply Fin.ext
  simp only [mirror]
  split_ifs <;> omega

/-- Folding commutes with sign reversal, also at a tie. -/
theorem fold_mirror (z : Fin P) : sourceFold P (mirror z) = sourceFold P z := by
  simp only [sourceFold, mirror]
  split <;> omega

/-- The positive-sign Fourier transform has the inverse transform's negated row. -/
theorem positive_entry (z m : Fin P) :
    QFTMatrix P z m = (QFTMatrix P)ᴴ (mirror z) m := by
  have hp : 0 < P := (Nat.zero_le z.val).trans_lt z.isLt
  rw [conjTranspose_apply, qftMatrix_apply, qftMatrix_apply]
  change _ = (starRingEnd ℂ) _
  rw [map_mul, map_inv₀, Complex.conj_ofReal, primRoot_conj_zpow]
  by_cases he : z.val = 0
  · simp [mirror, he]
  have hh : ((z.val : ℤ) * m.val) =
      -((m.val : ℤ) * (mirror z).val) + (P : ℤ) * m.val := by
    simp only [mirror, ite_eq_right he, Nat.cast_sub z.isLt.le]
    ring
  rw [hh, zpow_add₀ (primRoot_ne_zero _), zpow_mul (primRoot P) (P : ℤ),
    primRoot_zpow_natCast_eq_one hp, _root_.one_zpow, mul_one]

/-- The entrywise permutation is valid with arbitrary entangled spectator registers. -/
theorem positive_row {I : Type} [Fintype I] [DecidableEq I] (ψ : QState (Fin P × I))
    (z : Fin P) (i : I) :
    ApplyGate (TensorGate (QFTMatrix P) (1 : Matrix I I ℂ)) ψ (z, i) =
      ApplyGate (TensorGate (QFTMatrix P)ᴴ (1 : Matrix I I ℂ)) ψ (mirror z, i) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro p _
  change QFTMatrix P z p.1 * (1 : Matrix I I ℂ) i p.2 * ψ p =
    (QFTMatrix P)ᴴ (mirror z) p.1 * (1 : Matrix I I ℂ) i p.2 * ψ p
  rw [positive_entry z]

end Qatlib.Papers.QCounting98.MainResults.Count
