/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Inference.MarginalSBM.MarginalModel
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Detection, label recovery, and resource comparison

[SchmidhuberZlokapa2025Quartic], Definition 16, Theorem 22 and Section 6.
The theorem compares strong detection costs. Recovery events are specified
separately because label recovery is left open in the source.
-/

@[expose] public section

namespace Qatlib.Papers.QuarticSBM25.Detection

open Filter
open scoped Topology

/-- Both type I and type II errors tend to zero under strong detection. -/
def StrongDetection (falsePositive falseNegative : Nat → ℝ) : Prop :=
  Tendsto falsePositive atTop (𝓝 0) ∧ Tendsto falseNegative atTop (𝓝 0)

/-- A finite label-agreement count after an allowed relabeling of communities. -/
def agreementCount {n k : Nat} (truth estimate : Fin n → Fin k) (rename : Fin k ≃ Fin k) : Nat :=
  (Finset.univ.filter fun i => estimate i = rename (truth i)).card

/-- A finite weak-recovery event requires a count above the chance
baseline. The requested agreement threshold is an explicit parameter. -/
def WeakRecovery {n k : Nat} (truth estimate : Fin n → Fin k) (threshold : Nat) : Prop :=
  n / k < threshold ∧ ∃ rename : Fin k ≃ Fin k, threshold ≤ agreementCount truth estimate rename

/-- The success event for exact label recovery, up to a permutation. -/
def ExactRecovery {n k : Nat} (truth estimate : Fin n → Fin k) : Prop :=
  ∃ rename : Fin k ≃ Fin k, ∀ i, estimate i = rename (truth i)

/-- Exactly recovered labels clear every valid threshold above chance. -/
theorem exact_recovery_implies_weak {n k : Nat} {truth estimate : Fin n → Fin k}
    {threshold : Nat} (aboveChance : n / k < threshold) (within : threshold ≤ n)
    (exactLabels : ExactRecovery truth estimate) : WeakRecovery truth estimate threshold := by
  obtain ⟨rename, agrees⟩ := exactLabels
  exact ⟨aboveChance, rename, by simpa [agreementCount, agrees] using within⟩

/-- Counters keep the input and sparse access-cost model distinct from
quantum gates and classical work. -/
structure ResourceCounts where
  inputReads : Nat
  sparseOracleCalls : Nat
  quantumGates : Nat
  classicalOperations : Nat
  classicalBits : Nat
  qubits : Nat

/-- The classical Kikuchi leading factor in the runtime comparison. -/
noncomputable def classicalLeading (size : ℝ) (level : Nat) : ℝ :=
  size ^ (level : ℝ)

/-- The leading quantum factor, with the other costs in Theorem 22 left
outside this expression. -/
noncomputable def quantumLeading (size : ℝ) (level : Nat) : ℝ :=
  size ^ ((level : ℝ) / 4)

/-- The fourth-power relation holds for the leading factors alone. -/
theorem leading_factors_quartic {size : ℝ} (nonnegative : 0 ≤ size) (level : Nat) :
    quantumLeading size level ^ 4 = classicalLeading size level := by
  unfold quantumLeading classicalLeading
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonnegative]
  congr 1
  ring

/-- The normalized exponent of the two explicit powers of `n` in Theorem 22
is one quarter plus the ratio of tensor order to level. Other parameter-dependent
factors of the gate bound lie outside this calculation. -/
theorem normalized_gate_exponent (order level : ℝ) (hlevel : level ≠ 0) :
    (level / 4 + order) / level = 1 / 4 + order / level := by
  rw [add_div]
  congr 1
  field_simp

/-- At order four and level eight the two explicit size powers in Theorem 22
give the sixth power. The classical leading cost is the eighth power, which
is smaller than the fourth power of this quantum budget for every size above one. -/
theorem order_four_level_eight_exponents {size : ℕ} (hsize : 1 < size) :
    size ^ (8 / 4 + 4 : ℕ) = size ^ 6 ∧ size ^ 8 < (size ^ 6) ^ 4 := by
  refine ⟨rfl, ?_⟩
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right hsize (by decide)

end Qatlib.Papers.QuarticSBM25.Detection
