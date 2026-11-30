/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.GraphDecomp.EulerCover

open Qatlib.Foundations.GraphDecomp

example : bagRegionCount 0 4 = 5 := by decide

example : bagRegionCount 2 5 = 3 := by decide

example : bagRegionCount 2 6 = 4 := by decide

example (bags : Fin 2 → Finset (Fin 3)) (w : (⊤ : SimpleGraph (Fin 2)).Walk 0 1)
    (r : Fin (bagRegionCount 1 w.length))
    (hsize : ∀ i, (bags i).card ≤ 2)
    (hstep : ∀ ⦃i j⦄, (⊤ : SimpleGraph (Fin 2)).Adj i j → (bags j \ bags i).card ≤ 1) :
    (walkBagRegion bags w 1 r).card ≤ 3 :=
  walkBagRegion_card_le bags w 1 hsize hstep r
