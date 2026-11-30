/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonMarkov23.PoleMemory

set_option warningAsError true

open Qatlib.Papers.NonMarkov23

example (a : ℂ) (g : ℝ → ℂ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (memoryMode a g) (-a * memoryMode a g t + g t) t :=
  hasDerivAt_memoryMode a hg t

example (a : ℂ) (g : ℝ → ℂ) : memoryMode a g 0 = 0 := memoryMode_zero a g

example (K M : ℕ) : Fintype.card (Fin K × (Fin M ⊕ Bool)) = K * (M + 2) :=
  card_pole_parameters K M
