/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Approximants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frequency bounds for dyadic lattice regularization

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

theorem limited_taper (d j : ℕ) :
    Limited (2^j - 1) (fun z : Torus d => (taper j (scaled z) : ℂ)) := by
  induction j with
  | zero =>
    simp only [taper,Complex.ofReal_one]
    exact limited_const _ _
  | succ j ih =>
    simp only [taper,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    have h := ((limited_scaled d).scale ((((2:ℝ)^j)^2 : ℝ) : ℂ)).mul ih
    have h1 := ih.mul ((limited_const _ 1).sub h)
    have hp : 0 < (2:ℕ)^j := by positivity
    exact h1.widen (by rw [pow_succ];omega)

theorem limited_quotient (d j : ℕ) :
    Limited (2^j) (fun z : Torus d => (quotient j (scaled z) : ℂ)) := by
  induction j with
  | zero =>
    simp only [quotient,Complex.ofReal_zero]
    exact limited_const _ _
  | succ j ih =>
    simp only [quotient,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
    have h1 := (limited_taper d j).pow 2
    rw [pow_succ (2:ℕ) j]
    exact (ih.widen (by omega)).add ((h1.widen (by omega)).scale _)

/-- An integer grid larger than (d+1) times the dyadic step is sufficient. -/
theorem limited_smooth (d j : ℕ) :
    Limited (2^j * (d+1)) (fun z : Torus d => (smooth j z : ℂ)) := by
  have h : Limited (2^j*d) (fun z : Torus d =>
      ∑ i ∈ range d, (taper j (scaled z) : ℂ)^i) := by
    apply limited_sum (range d) (fun i z => (taper j (scaled z) : ℂ)^i)
    intro i hi
    exact ((limited_taper d j).pow i).widen
      (Nat.mul_le_mul (Nat.sub_le _ _) (mem_range.mp hi).le)
  simp only [smooth,regular,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [Nat.mul_succ,Nat.add_comm _ (2^j)]
  exact ((limited_quotient d j).mul h).scale _

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
