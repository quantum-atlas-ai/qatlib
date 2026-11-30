/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QuantumNewton.NewtonQStep

set_option warningAsError true

open Qatlib.Concepts.QuantumNewton

private def oneCoordinateRows : SparseResidual (Fin 2) 1 where
  column i _ := i
  evaluate _ xs := xs 0 ^ 2

example (x : Fin 2 → ℝ) (h : ℝ) :
    oneCoordinateRows.forwardJacobian x h 0 1 = 0 :=
  oneCoordinateRows.forward_jacobian_eq_zero x h 0 1 (fun _ => by
    change (0 : Fin 2) ≠ 1
    decide)

example {I : Type} [Fintype I] (J : Matrix I I ℝ) (b z : I → ℝ) (s : ℝ)
    (hb : residualLength b ≠ 0)
    (hz : (normalizedJacobian J s).mulVec z = fun i => -normalizedLoad b i) :
    J.mulVec (fun i => (residualLength b / s) * z i) = fun i => -b i :=
  decoded_newton_equation J b z s hb hz

example : primitiveQueries ⟨3, 5, 7⟩ 2 4 6 2 = (92, 66, 28) := by decide
