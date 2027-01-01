/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The continuous dispersion has frequency bound one

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

variable {k l : ℕ} {f g : Torus d → ℂ}

/-- A single coordinate is a character. -/
theorem mon_single (j : Fin d) (a : ℤ) (z : Torus d) :
    mon (Pi.single j a) z = ((z j ^ a : Circle) : ℂ) := by
  rw [mon,prod_eq_single_of_mem j (mem_univ _)]
  · simp
  · intro i _ hi
    simp [hi]

theorem limited_re (j : Fin d) : Limited 1 (fun z : Torus d => (((z j : ℂ).re : ℝ) : ℂ)) := by
  have h1 : Limited 1 (mon (Pi.single j 1)) := by
    apply Limited.tone
    intro i
    by_cases h : i = j <;> simp [h]
  have h2 : Limited 1 (mon (Pi.single j (-1))) := by
    apply Limited.tone
    intro i
    by_cases h : i = j <;> simp [h]
  convert (h1.add h2).scale (1/2) using 1
  funext z
  rw [mon_single,mon_single,zpow_one,zpow_neg_one,Circle.coe_inv_eq_conj,Complex.add_conj,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem limited_band (d : ℕ) : Limited 1 (fun z : Torus d => (band z : ℂ)) := by
  simp only [band,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_sub,
    Complex.ofReal_one]
  exact (limited_sum univ (fun i z => 1 - (((z i : ℂ).re : ℝ) : ℂ))
    (fun i _ => (limited_const 1 1).sub (limited_re i))).scale 2

/-- Normalization to the interval [0,1]. -/
def scaled (z : Torus d) := band z / (4*d)

theorem limited_scaled (d : ℕ) : Limited 1 (fun z : Torus d => (scaled z : ℂ)) := by
  simp only [scaled,div_eq_inv_mul,Complex.ofReal_mul]
  exact (limited_band d).scale _

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
