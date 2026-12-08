/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ErrTolQsd26.MainResults.DilationBoundary
import Qatlib.Papers.ErrTolQsd26.MainResults.Inconclusive

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ErrTolQsd26.MainResults

example : Augmented preparations unusedEffect ∧ unusedEffect ≠ 0 ∧
    (∀ k, IsDensityOperator (preparations k)) ∧
    ∀ (E : Fin 2 → Operator 3) (R : Operator 3), Augmented E R →
      success preparations (fun _ => 1 / 2) E ≤
        success preparations (fun _ => 1 / 2) preparations :=
  nonzero_inconclusive_optimum

example (k : Fin 2) : (preparations k * unusedEffect).trace = 0 :=
  concrete_inconclusive_silent k

example (V : Matrix (Fin 2) (Fin 1) ℂ) (hV : Vᴴ * V = 1)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P * P = P) :
    V * halfEffect * Vᴴ ≠ P :=
  forward_dilation_counterexample V hV P hP

example (k : Fin 2) :
    halfEmbeddingᴴ * (halfReadout k * halfEmbedding) = halfEffect :=
  half_embedding_compression.2 k
