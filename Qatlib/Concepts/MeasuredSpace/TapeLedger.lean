/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Workspace of an intermediate-measurement trace

Input is read-only, and output is written to a nonreadable stream. The
classical and quantum work tapes are indexed by packed prefixes. Each trace
uses the sum of the two work footprints. A measurement touches its qubit and
the classical location receiving its outcome.
-/

@[expose] public section

namespace Qatlib.Concepts.MeasuredSpace.TapeLedger

/-- Tape operations that determine the workspace touched in one step. -/
inductive Step where
  | inputRead (address : ℕ)
  | outputWrite (bit : Bool)
  | classical (address : ℕ)
  | hadamard (qubit : ℕ)
  | phaseT (qubit : ℕ)
  | controlledNot (control target : ℕ)
  | measure (qubit destination : ℕ)

/-- The used lengths of the classical and quantum work-tape prefixes. -/
structure Workspace where
  classicalCells : ℕ
  quantumCells : ℕ
  deriving DecidableEq

/-- Combining traces takes the maximum address footprint on each work tape. -/
def Workspace.merge (a b : Workspace) : Workspace :=
  ⟨max a.classicalCells b.classicalCells, max a.quantumCells b.quantumCells⟩

/-- Input reads and output writes carry no workspace charge. -/
def Step.workspace : Step → Workspace
  | .inputRead _ | .outputWrite _ => ⟨0, 0⟩
  | .classical i => ⟨i + 1, 0⟩
  | .hadamard q | .phaseT q => ⟨0, q + 1⟩
  | .controlledNot q r => ⟨0, max q r + 1⟩
  | .measure q i => ⟨i + 1, q + 1⟩

/-- The footprint of one executed trace of tape operations. -/
def footprint (trace : List Step) : Workspace :=
  trace.foldr (fun step used => step.workspace.merge used) ⟨0, 0⟩

/-- The total work-space charge, measured in classical cells plus qubits. -/
def charge (trace : List Step) : ℕ :=
  (footprint trace).classicalCells + (footprint trace).quantumCells

/-- Sequential execution combines the two work footprints by componentwise maxima. -/
theorem footprint_append (a b : List Step) :
    footprint (a ++ b) = (footprint a).merge (footprint b) := by
  induction a with
  | nil => simp [footprint, Workspace.merge]
  | cons s rest ih =>
    change s.workspace.merge (footprint (rest ++ b)) =
      (s.workspace.merge (footprint rest)).merge (footprint b)
    rw [ih]
    simp [Workspace.merge, Nat.max_assoc]

/-- Repeating a nonempty number of invocations that reuse the same tape
addresses leaves the workspace footprint unchanged. -/
theorem footprint_repeated (trace : List Step) (k : ℕ) :
    footprint ((List.replicate (k + 1) trace).flatten) = footprint trace := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, footprint_append, ih]
    cases footprint trace
    simp [Workspace.merge]

/-- Address bounds for each executed step bound the whole trace's work-tape prefixes. -/
theorem footprint_le (trace : List Step) (C Q : ℕ)
    (h : ∀ s ∈ trace, s.workspace.classicalCells ≤ C ∧ s.workspace.quantumCells ≤ Q) :
    (footprint trace).classicalCells ≤ C ∧ (footprint trace).quantumCells ≤ Q := by
  induction trace with
  | nil => simp [footprint]
  | cons step rest ih =>
    obtain ⟨hstepC, hstepQ⟩ := h step (by simp)
    obtain ⟨hrestC, hrestQ⟩ := ih (fun s hs => h s (by simp [hs]))
    exact ⟨Nat.max_le.mpr ⟨hstepC, hrestC⟩, Nat.max_le.mpr ⟨hstepQ, hrestQ⟩⟩

/-- The logarithmic input and precision widths used for the matrix-inversion budget. -/
def precisionWidth (dimension accuracyBits conditionBits : ℕ) : ℕ :=
  Nat.log2 (dimension + 1) + accuracyBits + conditionBits

/-- A trace whose addresses are bounded by constant multiples of the input
and precision widths has the sum of those multiples as its work-space budget. -/
theorem charge_le_width (trace : List Step) (n accuracyBits conditionBits c q : ℕ)
    (h : ∀ s ∈ trace,
      s.workspace.classicalCells ≤ c * precisionWidth n accuracyBits conditionBits ∧
      s.workspace.quantumCells ≤ q * precisionWidth n accuracyBits conditionBits) :
    charge trace ≤ (c + q) * precisionWidth n accuracyBits conditionBits := by
  obtain ⟨hc, hq⟩ := footprint_le trace _ _ h
  rw [charge, Nat.add_mul]
  exact Nat.add_le_add hc hq

/-- Comparing a certified linear bound in the input width with the squared
width gives a strict numerical inequality once the width exceeds the constant. -/
theorem charge_lt_squared_width (trace : List Step) {w c : ℕ} (hc : c < w)
    (h : charge trace ≤ c * w) : charge trace < w ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hc (by omega))

/-- Logarithmically bounded accuracy and condition bit widths preserve the
linear charge and fit below the squared input width once that width is large enough. -/
theorem charge_lt_log_sq_of_precision (trace : List Step)
    {n accuracyBits conditionBits c a : ℕ}
    (hprecision : accuracyBits + conditionBits ≤ a * Nat.log2 (n + 1))
    (hlarge : c * (a + 1) < Nat.log2 (n + 1))
    (hcharge : charge trace ≤ c * precisionWidth n accuracyBits conditionBits) :
    charge trace < Nat.log2 (n + 1) ^ 2 := by
  have hwidth : precisionWidth n accuracyBits conditionBits ≤ (a + 1) * Nat.log2 (n + 1) := by
    rw [precisionWidth, Nat.add_mul, Nat.one_mul]
    omega
  have hc := Nat.mul_le_mul_left c hwidth
  rw [← Nat.mul_assoc] at hc
  exact charge_lt_squared_width trace hlarge (Nat.le_trans hcharge hc)

end Qatlib.Concepts.MeasuredSpace.TapeLedger
