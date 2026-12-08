/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.AdiabLearn11.PenaltyGadgets.ClassifierTable
import Qatlib.Papers.AdiabLearn11.PenaltyGadgets.ProductPenalty
import Qatlib.Papers.AdiabLearn11.TrainingEncode.DictionarySize

open Qatlib.Papers.AdiabLearn11.PenaltyGadgets
open Qatlib.Papers.AdiabLearn11.TrainingEncode

example : Fintype.card (ClassifierLabel 1 4) = 0 := by rw [classifier_label_card]
example : Fintype.card (Fin 3 ⊕ Fin 2 ⊕ PairAncilla 3) = 8 := by rw [shared_register_card]; decide

example : tableFunction 11 false false = true ∧
    localScore (printedWeights 11) false false false false = 1 := by decide

example : (classifierMatrix (localWeights Bool.and)).mulVec
    (Pi.single (![true, false, false, false] : Fin 4 → Bool) 1) =
      Pi.single (![true, false, false, false] : Fin 4 → Bool) 1 := by
  apply classifier_matrix_on_basis Bool.and _ (by decide)
