/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction

@[expose] public section

/-!
# Untouched wires in the source circuit

The source product of gate matrices is block diagonal in every
wire omitted from that prefix. Starting in the all-zero state, the
circuit has no amplitude on a configuration with one on such a wire.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A matrix does not mix the distinct values of the selected wire. -/
def PreservesWire {n : ℕ} (q : Fin n) (A : Matrix (CompBasis n) (CompBasis n) ℂ) : Prop :=
  ∀ x y, x q ≠ y q → A x y = 0

/-- The identity matrix preserves each wire. -/
private theorem preserves_id {n : ℕ} (q : Fin n) :
    PreservesWire q (1 : Matrix (CompBasis n) (CompBasis n) ℂ) := by
  intro x y h
  exact Matrix.one_apply_ne (fun e => h (congrFun e q))

/-- A product of two matrices that preserve the same wire preserves it. -/
private theorem preserves_mul {n : ℕ} {q : Fin n}
    {A B : Matrix (CompBasis n) (CompBasis n) ℂ} (hA : PreservesWire q A) (hB : PreservesWire q B) :
    PreservesWire q (A * B) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : x q = z q
  · rw [hB z y (fun e => hxy (hz.trans e)), mul_zero]
  · rw [hA x z hz, zero_mul]

/-- Each two-qubit gate preserves all wires except its addressed pair. -/
theorem gate_untouched {n : ℕ} (gate : TwoQubitGate n) (q : Fin n)
    (hi : q ≠ gate.i) (hj : q ≠ gate.j) :
    PreservesWire q (gateMatrix gate) := by
  intro x y hxy
  have h : ¬ (∀ k : Fin n, k ≠ gate.i → k ≠ gate.j → x k = y k) := fun hp => hxy (hp q hi hj)
  simp [gateMatrix, h]

/-- Every prefix matrix leaves a wire untouched if that wire does not
occur in the prefix's gate list. -/
theorem prefix_untouched {n : ℕ} (gates : GateSeq n) (L : ℕ) (q : Fin n)
    (h : ∀ l : Fin L, q ≠ (gates l).i ∧ q ≠ (gates l).j) :
    PreservesWire q (prefixU gates L) := by
  unfold prefixU
  have fold {sequence : List (Fin L)} {A : Matrix (CompBasis n) (CompBasis n) ℂ}
      (hA : PreservesWire q A) :
      PreservesWire q (sequence.foldl (fun M i => gateMatrix (gates i) * M) A) := by
    induction sequence generalizing A with
    | nil => exact hA
    | cons l rest ih =>
      exact ih (preserves_mul (gate_untouched (gates l) q (h l).1 (h l).2) hA)
  exact fold (preserves_id q)

/-- A wire absent from a prefix stays at zero in its output state. -/
theorem alpha_untouched {n : ℕ} (gates : GateSeq n) (L : ℕ) (q : Fin n)
    (h : ∀ l : Fin L, q ≠ (gates l).i ∧ q ≠ (gates l).j)
    (basis : CompBasis n) (hbasis : basis q ≠ 0) :
    alpha gates L basis = 0 := by
  classical
  unfold alpha
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : y = (fun _ => 0)
  · subst y
    rw [prefix_untouched gates L q h basis (fun _ => 0) hbasis, zero_mul]
  · simp [zeroBasis, hy]

end Qatlib.Papers.AdiabEquiv04.MainResults
