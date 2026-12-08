/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Su11CatStats23.MainResults.MandelNumber

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.Su11CatStats23.MainResults

example {a : ℝ} (ha : a ≠ 0) : HasSum (fun n => catAmplitude a true n ^ 2) 1 :=
  cat_amplitude_hasSum ha true

example {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * catPhotonWeight x false n)
    (x ^ 2 + sourceMean x false) :=
  cat_photon_second_hasSum hx false

example {x : ℝ} (hx : 0 < x) : 0 < printedMandel x ∧ mandelQ x true < 0 ∧
    printedMandel x ≠ mandelQ x true :=
  ⟨printed_mandel_pos hx, odd_mandel_q_neg hx, printed_odd_mandel_ne hx⟩

example {x : ℝ} (hx : 0 < x) : ¬ printedMandel x < 0 :=
  printed_odd_inequality_false hx
