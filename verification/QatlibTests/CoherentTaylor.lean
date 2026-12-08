module

import Qatlib.Papers.Qubitization19.MainResults.CoherentTaylor

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.Qubitization19.MainResults.CoherentTaylor

example : Fintype.card (Workspace (Fin 3)) = 24 := workspace_card (Fin 3)
