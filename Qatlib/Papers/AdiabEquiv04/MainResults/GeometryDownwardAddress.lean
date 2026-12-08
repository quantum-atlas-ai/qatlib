/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryArrangedCircuit
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBits

@[expose] public section

/-!
# The downward off-diagonal address in v2

In arXiv:quant-ph/0405098v2, §4.1 and Figure 3, the interior
downward slot k acts on source rows (k−1,k). The explanation
on p. 26 instead places its eight-state block on (k,k+1).
The difference matters for legal history coordinates, even when
the gate is the identity.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- An interior one-based downward slot, with both adjacent rows present. -/
structure InteriorDownward (n R : ℕ) where
  /-- The round column of the gate. -/
  round : Fin R
  /-- The row at which the clock frontier advances, in paper indexing. -/
  count : ℕ
  /-- A previous row exists. -/
  beyondFirst : 1 < count
  /-- A following row exists. -/
  beforeLast : count < n

namespace InteriorDownward

/-- The current row, indexed from zero. -/
def row {n R : ℕ} (s : InteriorDownward n R) : Fin n :=
  ⟨s.count - 1, (Nat.sub_le _ _).trans_lt s.beforeLast⟩

/-- The following row, used by the p. 26 prose. -/
def nextRow {n R : ℕ} (s : InteriorDownward n R) : Fin n :=
  ⟨s.count, s.beforeLast⟩

/-- The clock shape entering the two-qubit gate. -/
def beforeShape {n R : ℕ} (s : InteriorDownward n R) : Shape n R :=
  downShape s.round.val (s.count - 1)

/-- The clock shape leaving the two-qubit gate. -/
def afterShape {n R : ℕ} (s : InteriorDownward n R) : Shape n R :=
  downShape s.round.val s.count

/-- The witness compares the actual consecutive legal shapes. -/
theorem consecutive_legal {n R : ℕ} (s : InteriorDownward n R) :
    LegalShape s.beforeShape ∧ LegalShape s.afterShape :=
  ⟨.downward _ _ s.round.isLt ((Nat.sub_le _ _).trans s.beforeLast.le),
   .downward _ _ s.round.isLt s.beforeLast.le⟩

/-- The two sites of the literal p. 26 off-diagonal explanation both start in the first phase. -/
theorem printed_pair_before {n R : ℕ} (s : InteriorDownward n R) :
    s.beforeShape (s.row, s.round.castSucc) = .first ∧
      s.beforeShape (s.nextRow, s.round.castSucc) = .first := by
  have hnext : ¬ s.count < s.count - 1 := by omega
  simp [beforeShape, downShape, row, nextRow, hnext]

/-- The ordered pair given by the circuit has the six-state phases of the printed eight-state block. -/
theorem circuit_pair_phases {n R : ℕ} (s : InteriorDownward n R) :
    s.beforeShape (previousRow s.row, s.round.castSucc) = .second ∧
      s.beforeShape (s.row, s.round.castSucc) = .first ∧
      s.afterShape (previousRow s.row, s.round.castSucc) = .second ∧
      s.afterShape (s.row, s.round.castSucc) = .second := by
  have hpos := s.beyondFirst
  have hprev : s.count - 1 - 1 < s.count - 1 := by omega
  have hprev' : s.count - 1 - 1 < s.count := by omega
  have hrow : s.count - 1 < s.count := by omega
  simp [beforeShape, afterShape, downShape, row, previousRow, hprev, hprev', hrow]

/-- The phase-changing row distinguishes the two legal endpoints as physical words. -/
theorem endpoints_ne {n R : ℕ} (s : InteriorDownward n R) (x y : CompBasis n) :
    placeBits s.afterShape x ≠ placeBits s.beforeShape y := by
  intro h
  have hs := congrArg shapeOf h
  rw [shape_place_bits, shape_place_bits] at hs
  have hr := congrFun hs (s.row, s.round.castSucc)
  rw [s.circuit_pair_phases.2.2.2, s.circuit_pair_phases.2.1] at hr
  contradiction

/-- The negative forward half of the embedded eight-state block, in row-target order.
The top row must be second phase on both sides, and the bottom row advances from first to second. -/
def pairTransfer {n R : ℕ} (a b : Site n R) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  exact fun x y =>
    if shapeOf x a = .second ∧ shapeOf y a = .second ∧
      shapeOf x b = .second ∧ shapeOf y b = .first ∧
      (∀ p, p ≠ a → p ≠ b → x p = y p) then
      -A ((x a).bit, (x b).bit) ((y a).bit, (y b).bit)
    else 0

/-- Add the two printed diagonal checks and the two directions at the literal p. 26 sites.
Here A is the payload in the forward direction, so the zero witness also applies if it is adjointed. -/
def printedMatrix {n R : ℕ} (s : InteriorDownward n R)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Basis n R) (Basis n R) ℂ := by
  classical
  let col := s.round.castSucc
  let F := pairTransfer (s.row, col) (s.nextRow, col) A
  exact basisProj (fun w => shapeOf w (previousRow s.row, col) = .second ∧
      shapeOf w (s.row, col) = .first)
    + basisProj (fun w => shapeOf w (s.row, col) = .second ∧
      shapeOf w (s.nextRow, col) = .first)
    + F + Fᴴ

/-- The literal sites annihilate the away-diagonal coefficient between the correct legal slices,
for every payload and every pair of computational words. -/
theorem printed_entry_zero {n R : ℕ} (s : InteriorDownward n R)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (x y : CompBasis n) :
    s.printedMatrix A (placeBits s.afterShape x) (placeBits s.beforeShape y) = 0 := by
  classical
  have hbefore :
      shapeOf (placeBits s.beforeShape y) (s.row, s.round.castSucc) = .first := by
    rw [shape_place_bits]
    exact s.printed_pair_before.1
  simp [printedMatrix, Matrix.add_apply, Matrix.conjTranspose_apply, basisProj, pairTransfer,
    s.endpoints_ne x y, hbefore]

/-- The intended forward clock transfer reappears at the Figure 3 sites for an identity payload. -/
theorem circuit_entry_identity {n R : ℕ} (s : InteriorDownward n R) (x : CompBasis n) :
    pairTransfer (previousRow s.row, s.round.castSucc) (s.row, s.round.castSucc) 1
      (placeBits s.afterShape x) (placeBits s.beforeShape x) = -1 := by
  classical
  have hspect : ∀ p : Site n R, p ≠ (previousRow s.row, s.round.castSucc) →
      p ≠ (s.row, s.round.castSucc) →
      placeBits s.afterShape x p = placeBits s.beforeShape x p := by
    intro p _ hp
    apply congrArg (fun t => Particle.withBit t (x p.1))
    by_cases hc : p.2.val = s.round.val
    · have hrow : p.1.val ≠ s.count - 1 := by
        intro he
        apply hp
        exact Prod.ext (Fin.ext he) (Fin.ext hc)
      have hcut : p.1.val < s.count ↔ p.1.val < s.count - 1 := by omega
      simp [afterShape, beforeShape, downShape, hc, hcut]
    · simp [afterShape, beforeShape, downShape, hc]
  rcases s.circuit_pair_phases with ⟨hbp, hbr, hap, har⟩
  have hbit (t : Shape n R) (p : Site n R) (h : (t p).Active) :
      (placeBits t x p).bit = x p.1 := particle_bit_with_bit h _
  have hb₁ := hbit _ _ (Or.inr hbp)
  have hb₂ := hbit _ _ (Or.inl hbr)
  have ha₁ := hbit _ _ (Or.inr hap)
  have ha₂ := hbit _ _ (Or.inr har)
  simp only [pairTransfer, shape_place_bits]
  rw [ite_eq_left ⟨hap, hbp, har, hbr, hspect⟩, ha₁, ha₂, hb₁, hb₂, Matrix.one_apply_eq]

/-- The printed propagation matrix omits the required identity-gate coefficient at every interior slot. -/
theorem printed_ne_circuit_identity {n R : ℕ} (s : InteriorDownward n R) (x : CompBasis n) :
    s.printedMatrix 1 (placeBits s.afterShape x) (placeBits s.beforeShape x) ≠
      pairTransfer (previousRow s.row, s.round.castSucc) (s.row, s.round.castSucc) 1
        (placeBits s.afterShape x) (placeBits s.beforeShape x) := by
  rw [s.printed_entry_zero, s.circuit_entry_identity]
  norm_num

end InteriorDownward
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
