/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Doubling.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Charging exactly the stages reached on each measurement history
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Doubling

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.PreparedRelativeAeAdaptiveLaw

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Sum an arbitrary per-call cost over the grids actually reached. -/
def spent (q : ℕ → ℝ) {L : ℕ} (p : Report L) := ∑ i ∈ Finset.range (calls p), q i

/-- The exact total charged Grover-query count. -/
def lookups {L : ℕ} (p : Report L) : ℕ :=
  ∑ i ∈ Finset.range (calls p), (adaptiveGrid i - 1)

/-- The total macro-gate count, including the three fixed gates per call. -/
def gates {L : ℕ} (p : Report L) : ℕ := 5 * lookups p + 3 * calls p

variable (hN : 0 < N) (S : Finset (Fin N)) (k L : ℕ)

include S in
/-- Each activated call uses a fresh counted circuit. The stop test uses
only the label measured at its output. -/
theorem costs (p : Report L) :
    let A := fun i => countedAECircuit (adaptiveGrid i) (QFTMatrix N) (⟨0,hN⟩ : Fin N)
    (∀ i, IsUnitaryCircuit (A i)) ∧
      (∑ i ∈ Finset.range (calls p), QueryCount (A i)) = lookups p ∧
      (∑ i ∈ Finset.range (calls p), GateCount (A i)) = gates p := by
  dsimp only
  have he := fun i => counted hN S (adaptiveGrid_two i)
  refine ⟨fun i => (he i).2.2,?_,?_⟩
  · simp_rw [fun i => (he i).1]
    rfl
  · simp_rw [fun i => (he i).2.1]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
      smul_eq_mul,mul_comm (calls p)]
    rfl

/-- Discrete tail summation for the exact program law, including timeout. -/
theorem by_stage (q : ℕ → ℝ) :
    ∑ p, (program hN S k L).prob p * spent q p =
      ∑ i ∈ Finset.range L, reach hN S k i * q i := by
  unfold spent
  rw [by_calls hN S k L (fun m => ∑ i ∈ Finset.range m, q i)]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ (f := fun i =>
      (reach hN S k i - reach hN S k (i+1)) * ∑ j ∈ Finset.range (i+1),q j),
      Finset.sum_range_succ (f := fun i => reach hN S k i * q i),
      Finset.sum_range_succ]
    linarith only [ih]

/-- Upper-bound both resources by charging only the visited grid sizes. -/
theorem charged (p : Report L) :
    (lookups p : ℝ) ≤ spent (fun i => adaptiveGrid i) p ∧
    (gates p : ℝ) ≤ 5 * spent (fun i => adaptiveGrid i) p := by
  have h : lookups p + calls p = ∑ i ∈ Finset.range (calls p), adaptiveGrid i := by
    conv_rhs =>
      arg 2; ext i
      rw [← Nat.sub_add_cancel (show 1 ≤ adaptiveGrid i from adaptiveGrid_pos i)]
    rw [Finset.sum_add_distrib]
    simp [lookups]
  have he : (lookups p:ℝ) + calls p = spent (fun i => adaptiveGrid i) p := by
    unfold spent
    rw [← Nat.cast_add,h,Nat.cast_sum]
  rw [gates,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  constructor <;> linarith only [he,Nat.cast_nonneg (calls p) (α := ℝ)]

end Qatlib.Papers.QSearchBoyer96.MainResults.Doubling
