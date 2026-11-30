/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SymGroupRep.TableauCounts

open Qatlib.Foundations.SymGroupRep

example : Fintype.card (StandardYoungTableau (singleRow 0)) = 1 :=
  standardYoungTableau_card_singleRow 0

example : hookLength (singleRow 5) (0, 2) = 3 :=
  hookLength_singleRow 5 2 (by decide)

open scoped BigOperators in
example : ∏ c ∈ (singleRow 4).cells, hookLength (singleRow 4) c = 24 :=
  prod_hookLength_singleRow 4
