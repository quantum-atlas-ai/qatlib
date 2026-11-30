/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.IsingAnneal22.TerminalRank

set_option warningAsError true

open Qatlib.Papers.IsingAnneal22
open Filter
open scoped BigOperators Topology

example (g : ℝ) (hg : 0 < g) : Tendsto (driverStrength g) (𝓝[>] (0 : ℝ)) atTop :=
  driver_strength_initial hg

example (g : ℝ) (hg : 0 < g) : (∑ n : Fin 4, rankProbability g n) = 1 :=
  (rank_law_normalized (by decide : 0 < (4 : ℕ)) hg).2

example (g : ℝ) :
    rankProbability g (0 : Fin 4) = (1 - rankRatio 4 g) / (1 - rankRatio 4 g ^ 4) :=
  ground_probability g
