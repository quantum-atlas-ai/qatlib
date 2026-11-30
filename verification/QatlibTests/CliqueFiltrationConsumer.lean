/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SimplicialOps.Membership.CliqueFiltration

open Qatlib.Concepts.SimplicialOps.Membership

-- A three-vertex candidate requests its three distinct edges.
example : (edgeRequests (Finset.univ : Finset (Fin 3))).card = 3 := by
  simpa using edge_requests_card (Finset.univ : Finset (Fin 3))

-- Exhaustively testing those edges against two witnesses charges eighteen reads.
example : 3 * (witnessPlan (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 2))).card = 18 := by
  simpa using witness_plan_read_count
    (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 2))

-- A Rips comparison includes the endpoint where distance equals the threshold.
example :
    cliqueMember (ripsAdjacency (fun _ _ : Fin 3 => 1) (fun _ _ => rfl) 1)
      (Finset.univ : Finset (Fin 3)) = true := by
  rw [rips_member_iff]
  exact fun _ _ _ _ _ => le_rfl
