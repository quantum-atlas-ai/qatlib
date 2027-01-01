/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Net

@[expose] public section

/-!
# A binary sorting network on sample records
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Bitonic

variable {I X : Type} {n d k b : ℕ}

/-- Exact number of ports after d doublings. -/
def ports : ℕ → ℕ
  | 0 => 1
  | d+1 => ports d + ports d

theorem ports_eq (d : ℕ) : ports d = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [ports,ih,pow_succ,mul_two]

theorem ports_pos (d : ℕ) : 0 < ports d := (ports_eq d).symm ▸ Nat.two_pow_pos d

def first (x : Fin (n+n) → X) (i : Fin n) := x (i.castAdd n)
def second (x : Fin (n+n) → X) (i : Fin n) := x (i.natAdd n)
def reverse (x : Fin n → X) (i : Fin n) := x i.rev

variable (key : X → ℕ)

/-- Comparator outputs retain the full payload even when keys coincide. -/
def low (x y : X) := if key x ≤ key y then x else y

def high (x y : X) := if key x ≤ key y then y else x

def lower (x : Fin (n+n) → X) (i : Fin n) := low key (first x i) (second x i)

def upper (x : Fin (n+n) → X) (i : Fin n) := high key (first x i) (second x i)

/-- Bitonic merge compares opposite ports and recurses on both results. -/
def merge : (d : ℕ) → (Fin (ports d) → X) → Fin (ports d) → X
  | 0, x => x
  | d+1, x =>
    Fin.append (merge d (lower key (n:=ports d) x)) (merge d (upper key x))

/-- Reversing the second recursively sorted half produces the bitonic
input to the last merge. The wiring is independent of all input values. -/
def sort : (d : ℕ) → (Fin (ports d) → X) → Fin (ports d) → X
  | 0, x => x
  | d+1, x =>
    merge key (d+1) (Fin.append (sort d (first (n:=ports d) x)) (reverse (sort d (second x))))

theorem low_iff (x y : X) (t : ℕ) : key (low key x y) ≤ t ↔ key x ≤ t ∨ key y ≤ t := by
  unfold low
  split <;> omega

theorem high_iff (x y : X) (t : ℕ) : key (high key x y) ≤ t ↔ key x ≤ t ∧ key y ≤ t := by
  unfold high
  split <;> omega

end Qatlib.Papers.LindbladSim16.MainResults.Bitonic
