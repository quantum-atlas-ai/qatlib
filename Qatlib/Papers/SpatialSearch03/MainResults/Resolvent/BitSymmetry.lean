/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.CubicOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact second moments of nearest half-grid displacements

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


/-- Flip one bit, leaving every other coordinate unchanged. -/
def toggleBit (i : Fin d) : HalfBits d ≃ HalfBits d where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := by funext j;by_cases h : j = i <;> simp [h]
  right_inv b := by funext j;by_cases h : j = i <;> simp [h]

theorem toggleBit_self (b : HalfBits d) (i : Fin d) :
    toggleBit i b i = !(b i) := by simp [toggleBit]

theorem toggleBit_other (b : HalfBits d) {i j : Fin d} (h : j ≠ i) :
    toggleBit i b j = b j := by simp [toggleBit,h]

theorem halfPair_size : Fintype.card (HalfPair 3) = 64 := by
  simp [HalfPair,HalfBits]

theorem halfStep_square (i : Fin 3) :
    ∑ p : HalfPair 3, (halfStep p i : ℝ)^2 = 32 := by
  let e := Equiv.prodCongr (toggleBit i) (Equiv.refl (HalfBits 3))
  let f (p : HalfPair 3) := (halfStep p i : ℝ)^2
  have he (p : HalfPair 3) : f p + f (e p) = 1 := by
    change (halfStep p i : ℝ)^2 + (halfStep (toggleBit i p.1,p.2) i : ℝ)^2 = 1
    simp only [halfStep,toggleBit_self]
    cases p.1 i <;> cases p.2 i <;> norm_num [bitValue]
  have h : ∑ p : HalfPair 3, (f p + f (e p)) = ∑ _p : HalfPair 3, (1:ℝ) :=
    sum_congr rfl fun p _ => he p
  rw [sum_add_distrib,Equiv.sum_comp e f,sum_const,card_univ,halfPair_size,nsmul_eq_mul] at h
  change ∑ p, f p = 32
  norm_num at h
  linarith

theorem halfStep_cross {i j : Fin 3} (h : i ≠ j) :
    ∑ p : HalfPair 3, (halfStep p i : ℝ) * halfStep p j = 0 := by
  let e := Equiv.prodCongr (toggleBit i) (toggleBit i)
  let f (p : HalfPair 3) := (halfStep p i : ℝ) * halfStep p j
  have he (p : HalfPair 3) : f (e p) = - f p := by
    have hi : halfStep (e p) i = - halfStep p i := by
      change halfStep (toggleBit i p.1,toggleBit i p.2) i = -halfStep p i
      simp only [halfStep,toggleBit_self]
      cases p.1 i <;> cases p.2 i <;> norm_num [bitValue]
    have hj : halfStep (e p) j = halfStep p j := by
      change halfStep (toggleBit i p.1,toggleBit i p.2) j = halfStep p j
      simp only [halfStep,toggleBit_other _ h.symm]
    rw [show f (e p) = (halfStep (e p) i : ℝ) * halfStep (e p) j from rfl,hi,hj,
      Int.cast_neg,neg_mul]
  have hh := Equiv.sum_comp e f
  simp_rw [he,sum_neg_distrib] at hh
  change ∑ p, f p = 0
  linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
