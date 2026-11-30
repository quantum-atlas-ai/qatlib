/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GenGraphWalk25.OracleSum

set_option warningAsError true

namespace QatlibTests.GeneralizedGraphRegression

open Qatlib.Papers.GenGraphWalk25.OracleSum

/-- The ordinary consumer can use the glued operator on two workspace blocks. -/
theorem component_action (oracles : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ)
    (state : Fin 2 → Fin 1 → ℂ) (e : Fin 2) :
    Matrix.mulVec (composedOracle oracles) (fun p => state p.1 p.2) ⟨e, 0⟩ =
      Matrix.mulVec (oracles e) (state e) 0 :=
  composed_action oracles state e 0

end QatlibTests.GeneralizedGraphRegression
