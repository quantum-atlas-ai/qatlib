/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonrevMarkov25.SzegedyFrame.CurvedWalkSpectrum
import all Qatlib.Papers.NonrevMarkov25.SzegedyFrame.CurvedWalkSpectrum
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MarkovChains.ReverseKernel
open Qatlib.Foundations.MatrixGeometry.StochasticFrame
open Qatlib.Concepts.SpectralFilter.BusySpectrum
open Qatlib.Concepts.WalkSearch.TauEmbedding
open Qatlib.Papers.NonrevMarkov25.SzegedyFrame

example {I : Type} [Fintype I] [DecidableEq I]
    (K : Model I) (a b : QState I) (lam : ℝ) (hl : 0 < lam) (hu : lam < 1)
    (ha : a ≠ 0)
    (hab : ((curved K.transition K.probability).map (algebraMap ℝ ℂ)) *ᵥ b = (lam : ℂ) • a)
    (hba : ((curved K.transition K.probability).map (algebraMap ℝ ℂ))ᴴ *ᵥ a = (lam : ℂ) • b)
    (s : Bool) :
    let A := encoder K
    let B := swap * reverseEncoder K
    let v := bipartiteTauLinear A B lam s (Sum.elim a b)
    v ≠ 0 ∧
      (swap * rangeReflection (reverseEncoder K) * swap * rangeReflection A) *ᵥ v =
        bipartitePhase lam s • v :=
  Qatlib.Papers.NonrevMarkov25.curved_walk_eigenvector K a b lam hl hu ha hab hba s

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.NonrevMarkov25.curved_walk_eigenvector
    ``Qatlib.Papers.QuantWalkSpec04.MainResults.Spectral.szegedyTheorem1_eigenstructure
