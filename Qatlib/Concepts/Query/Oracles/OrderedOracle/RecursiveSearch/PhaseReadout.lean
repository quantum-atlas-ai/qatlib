/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.OrderedOracle.RecursiveSearch.PaddedBlockSearch
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.QueryAlgorithm
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact phase-query base routines

This module supplies the base routine for recursive search from a normalized
unitary query circuit with zero-error readout. The doubled register and the
readout modulo its half-size give the phase convention of [FarhiEtAl1999],
Section 2. Query charges come from the circuit's query instructions.

An address can be attached coherently to a basis label and erased after a
diagonal comparison query. The address register includes the right sentinel.
The matrix restriction below models this access and leaves address computation,
workspace, and data-structure costs outside the comparison budget.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.OrderedOracle

open scoped BigOperators

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod

/-- Decode either half of the doubled query register to its underlying label. -/
def halfLabel {b : ℕ} (hb : 0 < b) (i : Fin (2 * b)) : Fin b :=
  ⟨i.val % b, Nat.mod_lt _ hb⟩

/-- The comparison phase, with opposite signs in the two halves of the register. -/
def signedComparison {b : ℕ} (i : Fin (2 * b)) (bit : Bool) : ℂ :=
  if bit = decide (i.val < b) then -1 else 1

/-- Diagonal access to a Boolean comparison oracle in the doubled phase convention. -/
noncomputable def comparisonPhase {b : ℕ} (hb : 0 < b) (oracle : Fin b → Bool) :
    Matrix (Fin (2 * b)) (Fin (2 * b)) ℂ :=
  Matrix.diagonal (fun i => signedComparison i (oracle (halfLabel hb i)))

/-- Every comparison phase oracle is unitary, including on non-threshold inputs. -/
theorem comparison_phase_unitary {b : ℕ} (hb : 0 < b) (oracle : Fin b → Bool) :
    comparisonPhase hb oracle ∈ Matrix.unitaryGroup (Fin (2 * b)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, comparisonPhase, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  dsimp only [signedComparison, Pi.mul_apply]
  split <;> simp_all

/-- An addressed comparison query using one extra location for the known right sentinel.
The original basis label is retained, so distinct branches remain orthogonal even
when they share the sentinel address. -/
noncomputable def addressedComparisonPhase {b n : ℕ} (oracle : Fin n → Bool) :
    Matrix (Fin (n + 1) × Fin (2 * b)) (Fin (n + 1) × Fin (2 * b)) ℂ :=
  Matrix.diagonal (fun p => signedComparison p.2 (paddedComparisons oracle p.1.val))

/-- Coherent address computation, a single addressed comparison, and address
uncomputation induce exactly the desired base oracle on the original register.
Out-of-range addresses are sent to the sentinel. -/
theorem comparison_phase_readdress {b n : ℕ} (hb : 0 < b)
    (oracle : Fin n → Bool) (addr : Fin b → ℕ) :
    (addressedComparisonPhase oracle).submatrix
        (fun i => (⟨min (addr (halfLabel hb i)) n,
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, i))
        (fun i => (⟨min (addr (halfLabel hb i)) n,
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, i)) =
      comparisonPhase hb (fun i => paddedComparisons oracle (addr i)) := by
  let embed (i : Fin (2 * b)) : Fin (n + 1) × Fin (2 * b) :=
    (⟨min (addr (halfLabel hb i)) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, i)
  have he : Function.Injective embed := fun _ _ h => congrArg Prod.snd h
  change (addressedComparisonPhase oracle).submatrix embed embed = _
  rw [addressedComparisonPhase, Matrix.submatrix_diagonal _ _ he, comparisonPhase]
  congr 1
  funext i
  dsimp only [embed]
  by_cases h : addr (halfLabel hb i) < n
  · simp [min_eq_left (Nat.le_of_lt h)]
  · simp [min_eq_right (Nat.le_of_not_gt h), paddedComparisons, h]

/-- The computational-basis outcomes decoded as gap `t`. -/
def gapOutcomes {b : ℕ} (hb : 0 < b) (t : Fin b) : Finset (Fin (2 * b)) :=
  Finset.univ.filter (fun i => halfLabel hb i = t)

/-- A normalized state has a basis outcome with strictly positive Born weight. -/
theorem exists_positive_born_weight {I : Type*} [Fintype I] (ψ : QState I) (hψ : Normalized ψ) :
    ∃ i, 0 < BornProb ψ i := by
  classical
  by_contra! hz
  have h := bornProb_sum_eq_one hψ
  simp [fun i => le_antisymm (hz i) (bornProb_nonneg ψ i)] at h

/-- If an event has probability one, every positive-weight basis outcome lies in it. -/
private theorem mem_of_born_pos {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : QState I} (hψ : Normalized ψ) {s : Finset I} (hs : 1 ≤ MeasureProb ψ s)
    {i : I} (hi : 0 < BornProb ψ i) : i ∈ s := by
  by_contra hn
  have hsum : ∑ j ∈ insert i s, BornProb ψ j ≤ 1 := by
    rw [← measureProb_univ hψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => bornProb_nonneg ψ j)
  rw [Finset.sum_insert hn] at hsum
  unfold MeasureProb at hs
  linarith

/-- Interpret a verified zero-error phase-query circuit as a threshold routine.
The choice of a positive-weight outcome represents ideal readout: all such
outcomes decode to the same gap on threshold inputs. -/
noncomputable def QueryAlgorithm.toThresholdRoutine {b : ℕ} (hb : 0 < b)
    (A : QueryAlgorithm (Fin (2 * b)))
    (solves : SolvesWithError
      (fun t : Fin b => comparisonPhase hb (fun i => decide (i < t)))
      (gapOutcomes hb) A.circuit A.start 0) : ExactThresholdRoutine b where
  run oracle := halfLabel hb (Classical.choose (exists_positive_born_weight _
    (A.normalized_output (comparison_phase_unitary hb oracle))))
  queries := QueryCount A.circuit
  exactness t := by
    have hs := solves t
    rw [sub_zero] at hs
    have hmem := mem_of_born_pos
      (A.normalized_output (comparison_phase_unitary hb (fun i => decide (i < t)))) hs
      (Classical.choose_spec (exists_positive_born_weight _
        (A.normalized_output (comparison_phase_unitary hb (fun i => decide (i < t))))))
    simpa [gapOutcomes] using hmem

end Qatlib.Concepts.OrderedOracle
