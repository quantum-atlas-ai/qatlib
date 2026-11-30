/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GramQueryCore.GramRealization.ChannelHelpers
public import Mathlib.Tactic

@[expose] public section


/-!
# Gram Marginal Readout Regression

Examples verify the Gram marginal readout: state families with identical Gram matrices give equal measurement marginals under any interleaving unitary, the tagged complex-amplitude state normalizes, an interference example cancels the target marginal to zero, and a zero-dimensional target readout gives zero mass.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
namespace QatlibTests.DouGramReadoutRegression
open Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout
open scoped BigOperators

example {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (U : Matrix I I ℂ) (w : I → Qatlib.Foundations.PureStateMath.QState J) (v : I → Qatlib.Foundations.PureStateMath.QState K)
    (h : ∀ a b, Qatlib.Foundations.PureStateMath.Inner (w a) (w b) = Qatlib.Foundations.PureStateMath.Inner (v a) (v b)) (i : I) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Foundations.PureStateMath.ApplyGate (Qatlib.Foundations.PureStateMath.TensorGate U (1 : Matrix J J ℂ)) (fun p => w p.1 p.2))
        (Finset.univ.filter (fun p : I × J => p.1 = i)) =
      Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Foundations.PureStateMath.ApplyGate (Qatlib.Foundations.PureStateMath.TensorGate U (1 : Matrix K K ℂ)) (fun p => v p.1 p.2))
        (Finset.univ.filter (fun p : I × K => p.1 = i)) :=
  Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.marginal_eq_of_gram U w v h i

-- Nontrivial complex amplitudes, a normalized state, and the full target marginal, rather than a comparison on a single accepted coordinate.
private noncomputable def complexInput : Fin 2 → Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  fun i b => if i = 0 then (if b = 0 then (3/5 : ℂ) else (4/5 : ℂ)*Complex.I) else 0

example : Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.taggedState complexInput) := by
  norm_num [Qatlib.Foundations.PureStateMath.Normalized, Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.taggedState, complexInput, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

example : Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.output (1 : Matrix (Fin 2) (Fin 2) ℂ) complexInput)
    (Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 = 0)) = 1 := by
  rw [Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.marginal_eq]
  norm_num [complexInput, Fin.sum_univ_two, Matrix.one_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

-- The complex interference terms are genuinely retained: for this unnormalized input, this matrix component cancels completely.
example : Qatlib.Foundations.PureStateMath.MeasureProb
    (Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.output (!![(1 : ℂ), Complex.I; Complex.I, 1])
      (fun i : Fin 2 => fun _ : Fin 1 => if i = 0 then (1 : ℂ) else Complex.I))
    (Finset.univ.filter (fun p : Fin 2 × Fin 1 => p.1 = 0)) = 0 := by
  rw [Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.marginal_eq]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one]

example (U : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → Qatlib.Foundations.PureStateMath.QState (Fin 0)) (i : Fin 2) :
    Qatlib.Foundations.PureStateMath.MeasureProb (Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.output U w) (Finset.univ.filter (fun p => p.1 = i)) = 0 := by
  rw [Qatlib.Concepts.GramQueryCore.GramRealization.GramMarginalReadout.marginal_eq]
  simp

end QatlibTests.DouGramReadoutRegression
