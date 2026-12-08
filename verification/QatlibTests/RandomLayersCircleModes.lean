module

import Qatlib.Papers.RandomLayers26.MainResults.CircleModes

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open Qatlib.Papers.RandomLayers26.MainResults.CircleModes

example :
    ∃ z : Circle,
      Dense ((Subgroup.closure (Measure.dirac z).support : Subgroup Circle) : Set Circle) ∧
      ∀ n : ℕ, ‖∫ w : Circle, (w : ℂ) ∂(Measure.dirac (z ^ n))‖ = 1 :=
  dense_dirac_mode

example (z w : Circle) (p : ℝ) (hp : 0 < p) (hp' : p < 1) (hzw : z ≠ w) :
    ‖(p : ℂ) * (z : ℂ) + ((1 - p : ℝ) : ℂ) * (w : ℂ)‖ < 1 :=
  two_point_contracts z w p hp hp' hzw
