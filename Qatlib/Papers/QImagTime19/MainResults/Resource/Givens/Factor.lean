/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Pivot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A counted two-level factorization in a prescribed basis order

Visit the first remaining column, correct its phase, and solve on
the remaining coordinates. Reassembly puts the inverse instructions
after the recursive program. The computation uses the actual input
entries, including in the zero-pivot case. The resulting instruction
list contains only two-level blocks and one-coordinate phases.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Factor a unitary whose nontrivial rows are in the given list.
The order is supplied explicitly, without a choice of pivots. -/
def factor : List I → Matrix I I ℂ → Run (List (TwoLevelInstruction I))
  | [], _ => ⟨[], 0⟩
  | x :: xs, U =>
    let p := pivot x xs U
    let r := factor xs p.value.1
    ⟨r.value ++ p.value.2, p.work + r.work⟩

theorem factor_length (xs : List I) (U : Matrix I I ℂ) :
    (factor xs U).value.length = xs.length * (xs.length+1) / 2 := by
  induction xs generalizing U with
  | nil => simp [factor]
  | cons x xs ih =>
    dsimp only [factor]
    rw [List.length_append, ih, pivot_length, List.length_cons]
    rw [show (xs.length+1)*(xs.length+1+1) =
        xs.length*(xs.length+1)+2*(xs.length+1) from by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Twice the arithmetic cost, with the linear correction moved to
the left to express the triangular count without truncated subtraction. -/
theorem factor_cost (xs : List I) (U : Matrix I I ℂ) :
    let d := Fintype.card I
    let k := xs.length
    2 * (factor xs U).work + (25 + 28*d) * k ≤
      (25 + 28*d) * k^2 + 2*(1 + 6*d)*k := by
  induction xs generalizing U with
  | nil => simp [factor]
  | cons x xs ih =>
    dsimp only [factor, List.length_cons]
    have h := ih (pivot x xs U).value.1
    dsimp only at h
    linarith only [h, pivot_work x xs U]

/-- For a full d-coordinate order the cost is bounded by `15d³`
real scalar operations, including square roots and exact zero tests. -/
theorem factor_cubic (xs : List I) (h : xs.length = Fintype.card I) (U : Matrix I I ℂ) :
    (factor xs U).work ≤ 15 * Fintype.card I ^ 3 := by
  have he := factor_cost xs U
  dsimp only at he
  rw [h] at he
  have ha (d : ℕ) : 9*d ≤ 2*d^2+23 := by
    by_cases hd : d ≤ 4
    · interval_cases d <;> decide
    nlinarith
  linarith only [he, Nat.mul_le_mul_left (Fintype.card I) (ha (Fintype.card I))]

/-- Each returned instruction is legal and the full multiplication
order reproduces every entry of the input, including global phase. -/
theorem factor_spec (xs : List I) (hx : xs.Nodup) {U : Matrix I I ℂ}
    (hu : U ∈ unitaryGroup I ℂ) (hfix : ∀ i, i ∉ xs → U i = (1 : Matrix I I ℂ) i) :
    let ts := (factor xs U).value
    (∀ g ∈ ts, twoLevelLegal g) ∧ twoLevelProgram ts = U := by
  induction xs generalizing U with
  | nil =>
    have he : U = 1 := by
      ext i j
      exact congrFun (hfix i (by simp)) j
    simp [factor, twoLevelProgram, he]
  | cons x xs ih =>
    let p := (pivot x xs U).value
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp hx
    obtain ⟨hv, hrest, hleg, he⟩ := pivot_spec h₁ hu hfix
    obtain ⟨hl, hm⟩ := ih h₂ hv hrest
    dsimp only [factor]
    refine ⟨?_, ?_⟩
    · intro g hg
      exact (List.mem_append.mp hg).elim (hl g) (hleg g)
    · rw [twoLevelProgram_append, hm]
      exact he

/-- Basis addresses in the library's binary register ordering. -/
def addresses (q : ℕ) : List (Reg q) :=
  List.ofFn (bitVecEquiv q).symm

/-- An exact deterministic two-level program from the local matrix.
Its arithmetic includes all data-dependent rotations and phases in
this program. -/
def decompose {q : ℕ} (U : Matrix (Reg q) (Reg q) ℂ) :
    Run (List (TwoLevelInstruction (Reg q))) :=
  factor (addresses q) U

/-- Correctness and simultaneous length and real-arithmetic bounds,
including a single phase when the register is empty. -/
theorem decompose_spec {q : ℕ} {U : Matrix (Reg q) (Reg q) ℂ}
    (hu : U ∈ unitaryGroup (Reg q) ℂ) :
    let r := decompose U
    (∀ g ∈ r.value, twoLevelLegal g) ∧ twoLevelProgram r.value = U ∧
      r.value.length = 2^q * (2^q+1) / 2 ∧ r.work ≤ 15 * 8^q := by
  have hx : (addresses q).Nodup := List.nodup_ofFn.mpr (bitVecEquiv q).symm.injective
  have hmem (i : Reg q) : i ∈ addresses q :=
    List.mem_ofFn.mpr ((bitVecEquiv q).symm.surjective i)
  have hd : Fintype.card (Reg q) = 2^q := Fintype.card_congr (bitVecEquiv q) |>.trans
    (Fintype.card_fin _)
  have hl : (addresses q).length = 2^q := List.length_ofFn
  have h := factor_spec (addresses q) hx hu (fun i hi => (hi (hmem i)).elim)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [decompose, factor_length, hl]
  · have hc := factor_cubic _ (hl.trans hd.symm) U
    rwa [hd, ← pow_mul, mul_comm q, pow_mul] at hc

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
