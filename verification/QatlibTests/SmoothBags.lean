/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.GraphDecomp.SmoothBags

open Qatlib.Foundations.GraphDecomp

private def first : SizedBag (Fin 3) 1 := ⟨{0, 1}, by decide⟩
private def last : SizedBag (Fin 3) 1 := ⟨{1, 2}, by decide⟩

example : ∃ w : (smoothBagGraph (Fin 3) 1).Walk first last, w.length = 1 := by
  obtain ⟨w, hlen, _⟩ := exists_smoothBag_walk first last
  have h : (last.val \ first.val).card = 1 := by decide
  exact ⟨w, hlen.trans h⟩
