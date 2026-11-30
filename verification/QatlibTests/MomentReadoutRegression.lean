/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MixingXu18.MomentReadout

set_option warningAsError true

open Qatlib.Papers.MixingXu18
open scoped BigOperators

example {I W : Type} [Fintype W] (mass : I → ℝ) (scratch : I → W → ℂ)
    (c : I) (hc : 0 ≤ mass c) (h : ∑ w, Complex.normSq (scratch c w) = 1) :
    ∑ w, Complex.normSq (gridAmplitude mass scratch c w) = mass c :=
  grid_born_marginal mass scratch c hc h

example {Grid : Type} {n : ℕ} (reference grid : Grid → ℝ) (config : Configuration Grid n)
    (e : ℝ) (hn : 0 < n) (href : ∀ a, |reference a| ≤ 1) (hgrid : ∀ a, |grid a| ≤ 1)
    (h : ∀ a, |grid a - reference a| ≤ e) :
    |particleMoment grid 4 config - particleMoment reference 4 config| ≤ 4 * e :=
  particle_moment_grid_error_le reference grid 4 config e hn href hgrid h

example (a : ℝ) (ha : |a| ≤ 1) (v : ℝ × ℝ) :
    readoutBlock a (readoutBlock a v) = v :=
  readout_block_involutive a ha v
