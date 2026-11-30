/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Int.Basic

public section

/-!
# Exact three-cell extensions and ordered sweeps

This finite instance of [Yao1993], Section 6, uses three head states and two
tape symbols. The new state chooses the movement and determines a reversible
write. The gate exchanges the center-input space with its orthogonal
processed-image space and fixes the complementary basis configurations.
The omitted Ramsey reduction in Theorem 5 is outside this calculation.
-/

namespace Qatlib.Papers.QCircuitYao93

/-- The two explicit coins: the identity and the Householder reflection for (1, 2, 2). -/
inductive SweepCoin where
  | identity
  | householder

/-- Transition coefficient with denominator 9, indexed by the old and new states. -/
def coinNumerator (coin : SweepCoin) (q r : ℕ) : ℤ :=
  let δ : ℤ := if q = r then 9 else 0
  match coin with
  | .identity => δ
  | .householder => δ - 2 * (if q = 0 then 1 else 2) * (if r = 0 then 1 else 2)

private def tapes : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (tapes n).flatMap fun w => [0 :: w, 1 :: w]

private def states := [0, 1, 2]

private def putHead (tape : List ℕ) (p q flag : ℕ) : List ℕ :=
  tape.set p (tape[p]?.getD 0 + 2 * (q + 1) + 8 * flag)

private def movedOutput (tape : List ℕ) (p r flag : ℕ) : List ℕ :=
  let bit := tape[p]?.getD 0
  let written := if r = 1 then bit else 1 - bit
  putHead (tape.set p written) (p + r - 1) r flag

/-- Decode an unprocessed head in the middle of an otherwise bare window. -/
def centerTape (w : List ℕ) : Option (List ℕ × ℕ) :=
  match w with
  | [a, b, c] =>
    if a < 2 ∧ c < 2 ∧ 10 ≤ b ∧ b < 16 then some ([a, b % 2, c], b / 2 - 5)
    else none
  | _ => none

/-- Decode a processed image of a center transition and undo its tape write. -/
def processedTape (w : List ℕ) : Option (List ℕ × ℕ) :=
  match w with
  | [a, b, c] =>
    if (a = 18 ∨ a = 19) ∧ b < 2 ∧ c < 2 then some ([a % 2, 1 - b, c], 0)
    else if a < 2 ∧ (b = 20 ∨ b = 21) ∧ c < 2 then some ([a, b % 2, c], 1)
    else if a < 2 ∧ b < 2 ∧ (c = 22 ∨ c = 23) then some ([a, 1 - b, c % 2], 2)
    else none
  | _ => none

/-- Sparse columns with a common integer denominator. Duplicate words contribute additively. -/
abbrev SparseColumns := List (List ℕ × ℤ)

/-- One column of the local extension, with denominator 9. The processed
branch applies the transpose coin after undoing the write and move. -/
def extensionColumn (coin : SweepCoin) (w : List ℕ) : SparseColumns :=
  match centerTape w with
  | some (tape, q) => states.map fun r => (movedOutput tape 1 r 2, coinNumerator coin q r)
  | none =>
    match processedTape w with
    | some (tape, r) => states.map fun q => (putHead tape 1 q 1, coinNumerator coin q r)
    | none => [(w, 9)]

private def amplitude (v : SparseColumns) (w : List ℕ) : ℤ :=
  (v.map fun (u, c) => if u = w then c else 0).sum

private def sameAmplitudes (v u : SparseColumns) : Bool :=
  (v ++ u).all fun (w, _) => decide (amplitude v w = amplitude u w)

private def applyColumns (column : List ℕ → SparseColumns) (v : SparseColumns) : SparseColumns :=
  v.flatMap fun (w, a) =>
    if a = 0 then [] else (column w).filterMap fun (u, b) =>
      if b = 0 then none else some (u, a * b)

private def localColumn (coin : SweepCoin) (j : ℕ) (w : List ℕ) : SparseColumns :=
  (extensionColumn coin ((w.drop j).take 3)).map fun (u, b) =>
    (w.take j ++ u ++ w.drop (j + 3), b)

private def resetMarker (code : ℕ) : ℕ :=
  if code / 8 = 1 then code + 8 else if code / 8 = 2 then code - 8 else code

private def sweep (coin : SweepCoin) (w : List ℕ) : SparseColumns :=
  let v := [0, 1, 2].foldl (fun v j => applyColumns (localColumn coin j) v) [(w, 1)]
  v.map fun (word, c) => (word.map resetMarker, c)

private def isBare (c : ℕ) : Bool := decide (c < 2)

private def isHead (c : ℕ) : Bool := decide (10 ≤ c ∧ c < 16 ∨ 18 ≤ c ∧ c < 24)

/-- The raw three-cell words encode five bits per cell. A legal word is
headless or has precisely one valid marked state. -/
def legalWindow (w : List ℕ) : Bool :=
  w.all (fun c => isBare c || isHead c) && decide (w.countP isHead ≤ 1)

/-- All triples of five-bit cell codes. -/
def rawWindows : List (List ℕ) :=
  (List.range 32).flatMap fun a =>
    (List.range 32).flatMap fun b => (List.range 32).map fun c => [a, b, c]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
/-- The raw three-cell space has 32768 words, with 152 legal configurations
and exactly 24 center inputs with an unprocessed head. -/
theorem three_cell_legal_count :
    rawWindows.length = 32768 ∧ rawWindows.countP legalWindow = 152 ∧
    rawWindows.countP (fun w => (centerTape w).isSome) = 24 := by
  decide +kernel

private def activeWindows : List (List ℕ) :=
  (tapes 3).flatMap fun tape => states.flatMap fun q =>
    [putHead tape 1 q 1, movedOutput tape 1 q 2]

/-- Check the square and transpose identities on all active sparse columns. -/
def checkExtension (coin : SweepCoin) : Bool :=
  activeWindows.all fun w =>
    (extensionColumn coin w).all (fun (u, _) => activeWindows.contains u) &&
    sameAmplitudes (applyColumns (extensionColumn coin) (extensionColumn coin w)) [(w, 81)] &&
    activeWindows.all fun u =>
      decide (amplitude (extensionColumn coin w) u = amplitude (extensionColumn coin u) w)

set_option maxRecDepth 32768 in
/-- Both local extensions are symmetric involutions on their active block,
with denominator 81 for the square. The complement is fixed separately. -/
theorem three_cell_extension_involutive :
    checkExtension .identity = true ∧ checkExtension .householder = true := by
  decide +kernel

/-- Away from the unprocessed center inputs and their processed outputs,
the local extension is the identity. -/
theorem three_cell_extension_fixes_complement (coin : SweepCoin) (w : List ℕ)
    (hcenter : centerTape w = none) (hprocessed : processedTape w = none) :
    extensionColumn coin w = [(w, 9)] := by
  simp [extensionColumn, hcenter, hprocessed]

/-- Compare the sweep and the direct step on every five-cell interior-head input. -/
def checkSweep (coin : SweepCoin) : Bool :=
  (tapes 5).all fun tape => [1, 2, 3].all fun p => states.all fun q =>
    sameAmplitudes (sweep coin (putHead tape p q 1))
      (states.map fun r => (movedOutput tape p r 1, 81 * coinNumerator coin q r))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- For each coin, sweeping the three windows of the five-cell tape and
resetting the marker agrees with one direct transition on all 288 legal
interior-head inputs. The common denominator is 729. -/
theorem five_cell_sweep_matches_step :
    checkSweep .identity = true ∧ checkSweep .householder = true := by
  decide +kernel

end Qatlib.Papers.QCircuitYao93
