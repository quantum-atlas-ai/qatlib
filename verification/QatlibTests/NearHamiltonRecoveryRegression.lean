/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NearHamilton04.QuotientHSP

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.HspRecovery.NormalizerLift
open Qatlib.Papers.NearHamilton04.QuotientHSP
open Qatlib.Papers.NonAbelianHSP01.MainResults (HiddenSubgroupInstance)

variable {G X : Type*} [Group G]

/-- An ordinary client can recover the hidden subgroup from complete quotient enumeration. -/
example [DecidableEq G] [Fintype (NormQuotient G)]
    (A : GroupAccess G) (I : HiddenSubgroupInstance G X) (N : NormalRoutine I)
    (M : Finset G) (hM : Subgroup.closure (M : Set G) = normalizerIntersection G)
    (representative : NormQuotient G → G)
    (hrep : ∀ x, project G (representative x) = x) :
    ∃ S, recover A I N M representative Finset.univ = some S ∧
      Subgroup.closure (S : Set G) = I.H :=
  recover_univ_generates A I N M hM representative hrep

/-- Word membership in the lifted product is interchangeable with quotient membership. -/
example (H : Subgroup G) (g : G) :
    project G g ∈ H.map (project G) ↔ g ∈ H ⊔ normalizerIntersection G :=
  project_mem_image_iff H g

#print axioms intersection_normal
#print axioms accept_eq_true_iff
#print axioms recover_univ_generates
#print axioms extending_draw_cardinality
