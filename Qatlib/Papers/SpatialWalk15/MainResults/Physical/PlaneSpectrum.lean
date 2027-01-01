/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CoordinateMaps
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary polynomial restriction on the nonconstant Hamming spectrum

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- The square of the line operator splits into repeated lines and
two orders of summation on each plane. -/
theorem line_square (f : Word q → ℂ) :
    lines (lines f) = (q:ℂ) • lines f + (2:ℂ) • planes f := by
  simp only [lines,planes,map_add,repeat_A,repeat_B,repeat_C,BA,CA,CB]
  module

/-- On the zero-sum subspace a further line sum multiplies the
aggregate of plane sums by 2q. -/
theorem plane_line {f : Word q → ℂ} (hf : ∑ i, f i = 0) :
    planes (lines f) = (2*q:ℂ) • planes f := by
  simp only [lines,planes,map_add,repeat_A,repeat_B,repeat_C,BA,CA,CB,
    map_smul,no_constant hf]
  module

/-- Every nonconstant eigenvalue of the line operator is 0, q or 2q. -/
theorem line_levels {f : Word q → ℂ} {x : ℂ} (hn : f ≠ 0) (hf : ∑ i, f i = 0)
    (he : lines f = x • f) : x = 0 ∨ x = q ∨ x = 2*q := by
  by_cases h2 : x = 2*q
  · exact Or.inr (Or.inr h2)
  have hp : planes f = 0 := by
    have hh := plane_line hf
    rw [he] at hh
    have hm : planes (x • f) = x • planes f := by simp [planes,smul_add]
    rw [hm] at hh
    exact (smul_eq_zero.mp (show (x-2*q) • planes f = 0 by
      rw [sub_smul,hh,sub_self])).resolve_left (sub_ne_zero.mpr h2)
  by_cases h1 : x = q
  · exact Or.inr (Or.inl h1)
  have hh := line_square f
  rw [he,hp,smul_zero,add_zero] at hh
  have hm : lines (x • f) = x • lines f := by simp [lines,smul_add]
  rw [hm,← he] at hh
  have hl : lines f = 0 := (smul_eq_zero.mp (show (x-q) • lines f = 0 by
    rw [sub_smul,hh,sub_self])).resolve_left (sub_ne_zero.mpr h1)
  exact Or.inl ((smul_eq_zero.mp (he.symm.trans hl)).resolve_right hn)

/-- An eigenstate of adjacency inherits the shifted line equation. -/
theorem line_shift {f : Word q → ℂ}
    (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f) :
    lines f = (((a+3:ℝ):ℂ)) • f := by
  funext i
  have ht := line_action f i
  rw [he,Pi.smul_apply,smul_eq_mul] at ht
  rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_ofNat,add_mul]
  exact ht.symm

/-- The actual unscaled adjacency eigenvalues orthogonal to the
constant vector are −3, q−3 and 2q−3, with no hidden level. -/
theorem off_levels {f : Word q → ℂ} (hn : f ≠ 0) (hf : ∑ i, f i = 0)
    (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f) :
    a = -3 ∨ a = (q:ℝ)-3 ∨ a = 2*q-3 := by
  rcases line_levels hn hf (line_shift he) with h|h|h
  · left
    have ht : a+3 = 0 := by exact_mod_cast h
    linarith
  · right; left
    have ht : a+3 = q := by exact_mod_cast h
    linarith
  right; right
  have ht : a+3 = 2*(q:ℝ) := by exact_mod_cast h
  linarith

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
