module

import Qatlib.Papers.ParabolicPDE24.FourierModel.StarEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.ParabolicPDE24

example :
    radialRate 1 (starSignalRHS (fun _ : Fin 2 => 2) (fun _ => 1)) +
      ∑ j : Fin 2, radialRate 1 (starFluxRHS (fun _ : Fin 2 => 2) (fun _ => 3) 1 (fun _ => 1) j)
    = -12 := by
  rw [starEnergy_rate]
  norm_num [Fin.sum_univ_two]
