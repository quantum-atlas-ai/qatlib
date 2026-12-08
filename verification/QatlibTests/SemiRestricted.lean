module

import Qatlib.Papers.QBoltzmann16.MainResults.SemiRestricted

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QBoltzmann16.MainResults.SemiRestricted

example (gamma : Fin 2 → ℝ) :
    (trace (NormedSpace.exp (hiddenField 2 gamma (fun _ => 0)) * hiddenZ 2 1)).re /
      (trace (NormedSpace.exp (hiddenField 2 gamma (fun _ => 0)))).re = 0 := by
  rw [hidden_z_magnetization]
  simp [siteMagnetization]
