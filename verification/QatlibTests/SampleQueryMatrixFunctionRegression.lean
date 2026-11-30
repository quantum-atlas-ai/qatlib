/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.SketchSpectral.EvenSVT.NumericsDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SketchSpectral.MatrixFunctions.MatrixFunctionDefs
public import Qatlib.Concepts.SketchSpectral.MatrixFunctions.MatrixFunction

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.SketchSpectral.MatrixFunctions
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.IntervalArith.IntervalOps
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.SketchSpectral.EvenSVT
open Qatlib.Concepts.SketchSpectral.SketchAnalysis
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-!
# Strict regression for the matrix-function layer

This file is a strict consumer of the **completed** part of the
matrix-function construction:

1. (Lemma 4.9): monotonicity of the original general
   `φ²ε⁻²log(1/δ)` sample rate in `φ`/`ε`/`δ`, the equivalence of the
   multiplicative and division budgets, the total sample count of the two
   stages, and the access construction time and ledger.
2. (Lemma 4.14): the source cutoff budget, the square of the
   attainable cutoff, the second-isometry budget, the `α⁻²` factor between the
   column and row budgets, and the **wiring of the frozen contracts** (the
   rank-retention half of `thresholdRankRetention` and the second-isometry
   half of `truncatedSketchSecondIsometry`).
3. (first Gram / Lemma 5.5 / 5.6): the actual failure mass of
   the first-stage Gram operator tail, the conversion from tail scale to
   sample counts, the log-factor lower bound and monotonicity of the operator
   range, and the rank log factor.
4. (classical output / numerical backend): the shape of
   `R†ū(CC†)R + f(0)I`, the SQ access count, and the RAM and integer
   bit-machine models.
5. (Theorem 7.1 / 7.2 and the §6 application batch): the
   duality factor between the two stage rates, the cost trade-off between
   Theorem 7.2 and 7.1, **F/Markov row control does not replace the Op-optimal
   rate**, and the three application endpoints QML/MMW/SDP.

The remaining obligations (the full probability-time derivation of the main
theorem of the paper — given `SQ_φ(A)` access, `f^(SV)(A)` can be computed in
`Õ(...)` time) are **not** anchored by this regression.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QuantumAlgorithm
namespace SampleQueryMatrixFunction

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-! ## 1. Lemma 4.9: the original general `φ²` sample rate and SQ access construction -/

/-- **Consumer**: the sample rate is monotone nondecreasing in the oversampling
parameter `φ` (concrete `φ=1` vs `φ=2`). -/
theorem consumer_rate_φ_mono :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate 1 (1 / 2) (1 / 4) ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate 2 (1 / 2) (1 / 4) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.g23_lemma49_rate_φ_mono 1 2 (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **Consumer**: the sample rate is monotone in the precision `ε` (concrete
`ε=1/2` vs `ε=1/4`). -/
theorem consumer_rate_ε_mono :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate 2 (1 / 2) (1 / 4) ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate 2 (1 / 4) (1 / 4) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.g23_lemma49_rate_ε_mono 2 (1 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Consumer**: the sample rate is monotone in the failure probability `δ`
(concrete `δ=1/4` vs `δ=1/2`). -/
theorem consumer_rate_δ_mono :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate 2 (1 / 2) (1 / 2) ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate 2 (1 / 2) (1 / 4) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.g23_lemma49_rate_δ_mono 2 (1 / 2) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: the multiplicative and division budgets are equivalent
(concrete `φ=2`, `ε=1/2`, `δ=1/4`, `r=64`). -/
theorem consumer_budget_iff :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleBudgetMul 2 (1 / 2) (1 / 4) 64
      ↔ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples 2 (1 / 2) (1 / 4) ≤ 64 := by
  have h : Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleBudgetMul 2 (1 / 2) (1 / 4) 64
      ↔ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples 2 (1 / 2) (1 / 4) ≤ 64 :=
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma49_budget_iff (2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ) (by norm_num) (64 : ℕ)
  exact h

/-- **Consumer**: the concrete budget `r=64` holds (the row and column stages
share the same rate). -/
theorem consumer_budget :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples 2 (1 / 2) (1 / 4) ≤ 64 ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49ColSamples 2 (1 / 2) (1 / 4) ≤ 64 ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleBudgetMul 2 (1 / 2) (1 / 4) 64 := by
  have hlog : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have h1 : (2 : ℝ) ^ 2 * Real.log 4 ≤ 16 := by nlinarith [hlog]
  have h2 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
  have h3 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  have hrow : Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples 2 (1 / 2) (1 / 4) ≤ 64 := by
    unfold Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate
    rw [h2, h3]
    nlinarith [h1]
  have hcol : Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49ColSamples 2 (1 / 2) (1 / 4) ≤ 64 := by
    unfold Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49ColSamples Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleRate
    rw [h2, h3]
    nlinarith [h1]
  exact ⟨hrow, hcol, (consumer_budget_iff).2 hrow⟩

/-- **Consumer**: the total sample count of the two stages is twice the
row-stage sample count (concrete parameters). -/
theorem consumer_total_is_two_row :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49TotalSamples 2 (1 / 2) (1 / 4) = 2 * Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples 2 (1 / 2) (1 / 4) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma49_total_is_two_row 2 (1 / 2) (1 / 4)

/-- **Consumer**: the SQ access construction time is `(r+c)·sqφ(A)`, and the
ledger reads are covered by it. -/
theorem consumer_access_runtime :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SketchTime 16 32 3 = (16 + 32) * 3 ∧
      (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.Lemma49Ledger.mk 16 32 3).samplerReads ≤ (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.Lemma49Ledger.mk 16 32 3).runtime ∧
      (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.Lemma49Ledger.mk 16 32 3).probReads ≤ (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.Lemma49Ledger.mk 16 32 3).runtime := by
  have h := Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma49_ledger_covers_reads (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.Lemma49Ledger.mk 16 32 3) (by norm_num)
  exact ⟨Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma49_sketch_time_shape 16 32 3, h.1, h.2⟩

/-! ## 2. Lemma 4.14: the source cutoff, probability events and the compact second isometry -/

/-- **Consumer**: the cutoff budget is the sum of twice the two Gram errors
(concrete `η₁=1/8`, `η₂=1/16`). -/
theorem consumer_cutoff_budget :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget (1 / 8) (1 / 16) = 2 * (1 / 8) + 2 * (1 / 16) ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget (1 / 8) (1 / 16) = 3 / 8 :=
  ⟨Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_cutoff_budget (1 / 8) (1 / 16), by norm_num [Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget]⟩

/-- **Consumer**: the square of the attainable cutoff is `σ_k² − 2η₁ − 2η₂`
(concrete parameters). -/
theorem consumer_cutoff_sq :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414Cutoff 2 (1 / 8) (1 / 16) ^ 2
      = 2 ^ 2 - Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget (1 / 8) (1 / 16) := by
  refine Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_cutoff_sq 2 (1 / 8) (1 / 16) ?_
  norm_num [Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget]

/-- **Consumer**: the second-isometry budget `η₂/α` is equivalent to
`η₂ ≤ τ²α` (concrete parameters). -/
theorem consumer_isometry_budget :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414IsometryBudget (1 / 16) (1 / 2) = 1 / 8 ∧
      (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414IsometryBudget (1 / 16) (1 / 2) ≤ (1 / 2) ^ 2 ↔
        (1 / 16 : ℝ) ≤ (1 / 2) ^ 2 * (1 / 2)) := by
  constructor
  · norm_num [Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414IsometryBudget]
  · exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_isometry_budget_iff (1 / 16) (1 / 2) (1 / 2) (by norm_num)

/-- **Consumer**: the column budget is `α⁻²` times the row budget (concrete
parameters). -/
theorem consumer_col_over_row :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414ColSamples 2 3 5 1 (1 / 2) (1 / 4)
      = Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414RowSamples 2 3 5 1 (1 / 4) * (1 / (1 / 2) ^ 2) := by
  exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_col_over_row 2 3 5 1 (1 / 2) (1 / 4) (by norm_num) (by norm_num)

/-- **Consumer (frozen wiring · rank-retention half)**: for a concrete cutoff
budget the frozen contract is wired up. -/
theorem consumer_frozen_retention {K C RS CT : Type} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] [Fintype RS] [DecidableEq RS] [Fintype CT] [DecidableEq CT]
    (A : Matrix K C ℂ) (R : Matrix RS C ℂ) (Cc : Matrix RS CT ℂ) (k : ℕ)
    (hkRS : k ≤ Fintype.card RS) (hkC : k ≤ Fintype.card C)
    (hσ : 0 < matrixSingularValues A k)
    (h1 : spectralFrobenius (Rᴴ * R - Aᴴ * A) ≤ 1 / 8)
    (h2 : spectralFrobenius (Cc * Ccᴴ - R * Rᴴ) ≤ 1 / 16)
    (hcut : (1 / 2) * (1 / 2) + Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget (1 / 8) (1 / 16)
      ≤ (matrixSingularValues A k) ^ 2) :
    ∀ i : ℕ, i < k → 1 / 2 ≤ matrixSingularValues Cc i := by
  exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_frozen_retention A R Cc k (1 / 8) (1 / 16) (1 / 2) (by norm_num)
    (by norm_num) hkRS hkC hσ h1 h2 hcut

/-- **Consumer (frozen wiring · second-isometry half)**: for concrete `τ`,
`α`, `η₂` the frozen contract is wired up. -/
theorem consumer_frozen_second_isometry {C RS CT : Type} [Fintype C] [DecidableEq C]
    [Fintype RS] [DecidableEq RS] [Fintype CT] [DecidableEq CT]
    (R : Matrix RS C ℂ) (Cc : Matrix RS CT ℂ)
    (h2 : spectralFrobenius (Cc * Ccᴴ - R * Rᴴ) ≤ 1 / 16)
    (hbudget : (1 / 16 : ℝ) ≤ (1 / 2) * (1 / 2) * (1 / 2)) :
    ‖Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414SecondIsometryResidual R Cc (1 / 2)‖ ≤ 1 / 2 := by
  exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_frozen_second_isometry R Cc (1 / 2) (1 / 2) (1 / 16)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num) h2 hbudget

/-! ## 3. RV concentration of the first Gram and the operator range of Lemma 5.5/5.6 -/

/-- **Consumer**: the actual failure mass of the first Gram is exactly the
frozen operator-tail event. -/
theorem consumer_first_gram_bad_mass {K C : Type} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (p : FinDist K) (r : ℕ) (A : Matrix K C ℂ) (η : ℝ) :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.firstGramBadMass p r A η = Qatlib.Concepts.SketchSpectral.SketchAnalysis.compactGramOperatorBadMass p r A η :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_first_gram_bad_mass_eq_frozen p r A η

/-- **Consumer**: when the sample budget holds, the tail scale of the
first-stage Gram is at most `ε·E` (concrete parameters). -/
theorem consumer_first_gram_tail_scale :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.firstGramTailScale 2 (1 / 4) 4096 4 ≤ (1 / 2) * 4 := by
  refine Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_first_gram_tail_scale_le (2 : ℝ) (1 / 4 : ℝ) (4096 : ℕ) (4 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hlog : Real.log 16 ≤ 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  norm_num
  nlinarith [hlog]

/-- **Consumer**: the operator-range width of Lemma 5.5 and its log-factor
lower bound (concrete parameters). -/
theorem consumer_lemma55_log_factor :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma55OperatorRange 1 5 = 5 - 1 ∧ 1 ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma55LogFactor 1 5 1 := by
  constructor
  · exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma55_operator_range 1 5
  · exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma55_log_factor_ge_one 1 5 1 (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: the wider the operator range, the larger the Lemma 5.5 log
factor (concrete parameters). -/
theorem consumer_lemma55_log_factor_mono :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma55LogFactor 1 3 1 ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma55LogFactor 1 7 1 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma55_log_factor_mono 1 3 7 1 (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: the rank log factor of Lemma 5.6 and its lower-bound form
(concrete parameters). -/
theorem consumer_lemma56_rank_log :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma56RankLog 3 5 = Real.log 3 ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma56RankLogLower 3 5 2 = Real.log 2 ∧
      Real.log (2 : ℝ) ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma56RankLog 3 5 := by
  have hdef := Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma56_rank_log_lower_def 3 5 2
  have hlow := Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma56_rank_log_lower 3 5 2 (by norm_num) (by norm_num)
  refine ⟨by norm_num [Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma56RankLog], ?_, hlow⟩
  norm_num [Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma56RankLogLower]

/-! ## 4. The classical SQ output, access and runtime -/

/-- **Consumer**: the classical output has the shape `R†ū(CC†)R + f(0)·I`. -/
theorem consumer_classical_output {C RS : Type} [Fintype C] [DecidableEq C]
    [Fintype RS] [DecidableEq RS]
    (f0 : ℂ) (R : Matrix RS C ℂ) (u : Matrix RS RS ℂ) :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.classicalOutput f0 R u = Rᴴ * u * R + f0 • (1 : Matrix C C ℂ) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_classical_output_shape f0 R u

/-- **Consumer**: the SQ access count of the output is covered by the access
construction time (concrete parameters). -/
theorem consumer_output_access :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.outputSqQueries 16 32 ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SketchTime 16 32 3 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_output_sq_queries_le_time 16 32 3 (by norm_num)

/-- **Consumer**: the integer bit-machine model is no smaller than the RAM
model (concrete parameters). -/
theorem consumer_output_bit_time :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.outputRamOps 16 32 64 ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.outputBitTime 16 32 64 8 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_output_ram_le_bit 16 32 64 8 (by norm_num)

/-! ## 5. The numerical SVD / frames / phase / function evaluation backend -/

/-- **Consumer**: the backend query count, RAM model and integer bit model
(concrete parameters). -/
theorem consumer_backend_costs :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.backendQueryCost 16 32 4 = 16 + 32 + 4 * 4 ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.backendRamWords 16 32 4 64 ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.backendBitTime 16 32 4 64 8 ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.functionEvaluationCost 4 = 4 * 4 := by
  refine ⟨Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_backend_query_cost 16 32 4,
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_backend_ram_le_bit 16 32 4 64 8 (by norm_num),
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_function_evaluation_cost 4⟩

/-- **Consumer**: the frame power is at most `1` and the numerical SVD
iteration count is positive (concrete parameters). -/
theorem consumer_frame_and_svd :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.framePower 4 8 ≤ 1 ∧ 0 < Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.numericalSvdIterations (1 / 2) := by
  refine ⟨Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_frame_power_le_one 4 8 (by norm_num) (by norm_num),
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_numerical_svd_iterations_pos (1 / 2) (by norm_num) (by norm_num)⟩

/-! ## 6. The Theorem 7.1 / 7.2 endpoints and the QML/MMW/SDP applications -/

/-- **Consumer**: the duality factor between the two stage rates of
Theorem 7.1 (concrete parameters). -/
theorem consumer_th71_two_stage :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th71ColSamples 2 1 3 5 (1 / 2) (1 / 4) * 5 ^ 2
      = Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th71RowSamples 2 1 3 5 (1 / 2) (1 / 4) * 3 ^ 2 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_th71_two_stage_factor 2 1 3 5 (1 / 2) (1 / 4)

/-- **Consumer**: the cost trade-off between Theorem 7.2 and Theorem 7.1
(concrete parameters). -/
theorem consumer_th72_factor :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th72RowSamples 2 1 3 5 (1 / 2) (1 / 4) * (5 ^ 2 * (1 / 2) ^ 4)
      = Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th71RowSamples 2 1 3 5 (1 / 2) (1 / 4) * (3 ^ 2 * 1 ^ 4) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_th72_vs_th71_factor 2 1 3 5 (1 / 2) (1 / 4) (by norm_num)

/-- **Consumer**: the rank budget of Theorem 7.2 (concrete parameters). -/
theorem consumer_th72_rank_budget :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th72RankSamples 1 5 (1 / 2) = 5 ^ 2 * 1 ^ 2 / (1 / 2) ^ 2 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_th72_rank_budget 1 5 (1 / 2)

/-- **Consumer**: F/Markov row control does not replace the Op-optimal rate
(concrete parameters). -/
theorem consumer_markov_row_control :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.opOptimalRowSamples 2 2 4 1 (1 / 4) ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.markovRowSamples 2 4 (1 / 2) (1 / 4) :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_markov_row_control_not_tighter 2 2 4 1 (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: the three application endpoints QML/MMW/SDP (concrete
parameters). -/
theorem consumer_applications :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.qmlApplicationSamples 2 1 3 5 (1 / 2) (1 / 4) = Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th71RowSamples 2 1 3 5 (1 / 2) (1 / 4) ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.mmwApplicationSamples 2 1 3 5 (1 / 2) (1 / 4) = Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th71ColSamples 2 1 3 5 (1 / 2) (1 / 4) ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.sdpApplicationSamples 2 1 3 5 (1 / 2) (1 / 4) = Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.th72RowSamples 2 1 3 5 (1 / 2) (1 / 4) := by
  exact ⟨Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_qml_application_endpoint 2 1 3 5 (1 / 2) (1 / 4),
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_mmw_application_endpoint 2 1 3 5 (1 / 2) (1 / 4),
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_sdp_application_endpoint 2 1 3 5 (1 / 2) (1 / 4)⟩

/-- **Consumer**: the SDP application saves no more than the QML application
(concrete parameters). -/
theorem consumer_sdp_not_tighter :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.qmlApplicationSamples 2 1 3 5 (1 / 2) (1 / 4) ≤ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.sdpApplicationSamples 2 1 3 5 (1 / 2) (1 / 4) := by
  refine Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_sdp_application_not_tighter 2 1 3 5 (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) ?_
  norm_num

/-! ## 7. The two-sketch optimal rank/log sample budget -/

/-- **Consumer**: the optimal row-stage budget contains the rank-log factor
(concrete parameters). -/
theorem consumer_two_sketch_row_budget :
    Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.requiredRowSamples 1 (1 / 2) 2 (1 / 4) 4 3
      = 32 * 2 ^ 2 * Real.log (2 / ((1 / 4) / 3)) * (1 * Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.rankLogFactor 3) ^ 2 * 4 ^ 2
        / (1 / 2) ^ 2 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_two_sketch_row_budget_has_rank_log 1 (1 / 2) 2 (1 / 4) 4 3

/-- **Consumer**: the rank-log factor is at least `1` (concrete parameters). -/
theorem consumer_rank_log_factor : 1 ≤ Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.rankLogFactor 3 :=
  Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_rank_log_factor_ge_one 3

/-! ## 8. Degenerate branches: zero error, zero retained directions and empty index types -/

/-- **Consumer (zero branch)**: the failure probability mass of the zero
source matrix is identically `0`. -/
theorem consumer_first_gram_bad_mass_zero {K C : Type} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (p : FinDist K) (r : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.firstGramBadMass p r (0 : Matrix K C ℂ) η = 0 := by
  exact Qatlib.Concepts.SketchSpectral.SketchAnalysis.compactGramOperatorBadMass_zero K C p r η hη

/-- **Consumer (zero branch)**: when the two Gram errors are zero, both the
cutoff budget and the second-isometry budget are zero. -/
theorem consumer_zero_error_budget :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget 0 0 = 0 ∧ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414IsometryBudget 0 (1 / 2) = 0 := by
  norm_num [Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget, Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414IsometryBudget]

/-- **Consumer (empty retained directions)**: for `k = 0` the rank-retention
conclusion holds trivially. -/
theorem consumer_frozen_retention_empty {K C RS CT : Type} [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] [Fintype RS] [DecidableEq RS] [Fintype CT] [DecidableEq CT]
    (A : Matrix K C ℂ) (R : Matrix RS C ℂ) (Cc : Matrix RS CT ℂ)
    (hkRS : 0 ≤ Fintype.card RS) (hkC : 0 ≤ Fintype.card C)
    (hσ : 0 < matrixSingularValues A 0)
    (h1 : spectralFrobenius (Rᴴ * R - Aᴴ * A) ≤ 1 / 8)
    (h2 : spectralFrobenius (Cc * Ccᴴ - R * Rᴴ) ≤ 1 / 16)
    (hcut : (1 / 2) * (1 / 2) + Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget (1 / 8) (1 / 16)
      ≤ (matrixSingularValues A 0) ^ 2) :
    ∀ i : ℕ, i < 0 → 1 / 2 ≤ matrixSingularValues Cc i := by
  exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_frozen_retention A R Cc 0 (1 / 8) (1 / 16) (1 / 2) (by norm_num)
    (by norm_num) hkRS hkC hσ h1 h2 hcut

/-- **Consumer (empty index type)**: over the empty index type the operator
norm of the second-isometry residual is zero. -/
theorem consumer_empty_second_isometry :
    ‖Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414SecondIsometryResidual (0 : Matrix (Fin 0) (Fin 0) ℂ)
      (0 : Matrix (Fin 0) (Fin 0) ℂ) (1 / 2)‖ ≤ 1 / 2 := by
  have h2 : spectralFrobenius ((0 : Matrix (Fin 0) (Fin 0) ℂ)
        * (0 : Matrix (Fin 0) (Fin 0) ℂ)ᴴ
      - (0 : Matrix (Fin 0) (Fin 0) ℂ) * (0 : Matrix (Fin 0) (Fin 0) ℂ)ᴴ) ≤ 0 := by
    simp [spectralFrobenius]
  exact Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause23_lemma414_frozen_second_isometry (0 : Matrix (Fin 0) (Fin 0) ℂ)
    (0 : Matrix (Fin 0) (Fin 0) ℂ) (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
    h2 (by norm_num)


/-! ## Endpoint consumers -/

/-- **Endpoint consumer**: for the concrete 1×1 source, parameters and
hypotheses, the first four legs of the unit output entry of the matrix-function
layer hold simultaneously (the Lemma 4.9 total budget and the
multiplicative/division budget equivalence, the Lemma 4.14 cutoff budget and
second-isometry budget equivalence).  The remaining twelve legs of the endpoint
(Lemma 5.5/5.6, the classical output and access models, the numerical backend,
Th 7.1/7.2 and the three applications) are given by the same call. -/
theorem endpoint_consumer :
    Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49TotalSamples (2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ)
        = 2 * Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples (2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49SampleBudgetMul (2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ) 16
          ↔ Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma49RowSamples (2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ) ≤ 16) ∧
      Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414CutoffBudget (1 / 8 : ℝ) (1 / 16 : ℝ) = 2 * (1 / 8 : ℝ) + 2 * (1 / 16 : ℝ) ∧
      (Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.lemma414IsometryBudget (1 / 16 : ℝ) (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ 2
          ↔ (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) := by
  have h := Qatlib.Concepts.SketchSpectral.MatrixFunctions.ConstructionStageB.StageBSQMATRIXFUNCTION.clause25_endpoint (C := Fin 1) (RS := Fin 1) (φ := 2) (ε := 1 / 2) (δ := 1 / 4)
    (normA := 1) (normAF := 1) (L := 2) (r := 16) (c := 8) (perSample := 1) (n := 4)
    (w := 8) (η₁ := 1 / 8) (η₂ := 1 / 16) (τ := 1 / 2) (α := 1 / 2) (k := 1) (m := 2)
    (ra := 4) (rb := 2) (a := 0) (b := 1) (diff := 1 / 2) (f0 := 0)
    (R := (1 : Matrix (Fin 1) (Fin 1) ℂ)) (u := (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end SampleQueryMatrixFunction
end QuantumAlgorithm
