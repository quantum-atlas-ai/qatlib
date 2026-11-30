/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.HomotopyLift.AuxProduct.QuadraticAuxiliarySpace

open Qatlib.Concepts.HomotopyLift.AuxProduct

example : Fintype.card (AuxiliaryLabels 2) = 8 :=
  auxiliary_label_count 2

example : (rowDependencies 3).card = 6 :=
  row_dependencies_card 3
