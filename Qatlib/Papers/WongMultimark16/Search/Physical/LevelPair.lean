/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.EnergyLevel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The genuine pair of energies associated with a transfer

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}

/-- A pair near the stated energies and a bound on its splitting.
This does not assert that the two levels are consecutive in the spectrum. -/
def Splitting (H : Matrix V V ℂ) (E δ a : ℝ) :=
  ∃ l u : ℝ, l < u ∧ Level H l ∧ Level H u ∧ |l-(E-δ)| ≤ a ∧
    |u-(E+δ)| ≤ a ∧ |(u-l)-2*δ| ≤ 2*a

omit [DecidableEq V] in
/-- Control the norms of the two test vectors by a marked-event measurement. -/
theorem pair_size (hc : ∀ w, ‖T w‖ ≤ ‖w‖) (hv : ‖T v‖ = 1)
    (hx : ‖u-x‖ ≤ a) (hy : ‖y-v‖ ≤ b) (hu : ‖T u‖ ≤ d) (he : a+b+d ≤ 1/2) :
    1/2 ≤ ‖x+y‖ ∧ 1/2 ≤ ‖x-y‖ := by
  have h₀ := (hc _).trans hx
  have h₁ := (hc _).trans hy
  rw [map_sub,norm_sub_rev] at h₀ h₁
  have hr : ‖T x‖ ≤ a+d := (norm_le_norm_sub_add _ _).trans (add_le_add h₀ hu)
  have ht : 1 ≤ b + ‖T y‖ := hv.symm.le.trans
    ((norm_le_norm_sub_add _ _).trans (add_le_add h₁ le_rfl))
  constructor
  · refine le_trans ?_ (hc (x+y))
    rw [map_add]
    have hs := norm_sub_le (T x+T y) (T x)
    rw [add_sub_cancel_left] at hs
    linarith
  · refine le_trans ?_ (hc (x-y))
    rw [map_sub,norm_sub_rev]
    linarith [norm_le_norm_sub_add (T y) (T x)]

/-- Both signs of an approximate exchange give genuine levels of the full
Hamiltonian once the residual is smaller than the predicted half-gap. -/
theorem splitting (hh : H.IsHermitian) (hs : 1/2 ≤ ‖x+y‖ ∧ 1/2 ≤ ‖x-y‖)
    (hi : ‖op H x - (E:ℂ) • x + (δ:ℂ) • y‖ ≤ ε)
    (ho : ‖op H y - (E:ℂ) • y + (δ:ℂ) • x‖ ≤ ε)
    (hb : 4*ε ≤ a) (ha : a < δ) : Splitting H E δ a := by
  have hε := (norm_nonneg _).trans hi
  have hz : 0 ≤ a := by linarith
  have hp : ‖op H (x+y) - ((E-δ:ℝ):ℂ) • (x+y)‖ ≤ a*‖x+y‖ := by
    have he := (norm_add_le _ _).trans (add_le_add hi ho)
    refine le_trans ?_ (show ε+ε ≤ a*‖x+y‖ by
      linarith [mul_le_mul_of_nonneg_left hs.1 hz])
    convert he using 2
    rw [map_add,Complex.ofReal_sub]
    module
  have hm : ‖op H (x-y) - ((E+δ:ℝ):ℂ) • (x-y)‖ ≤ a*‖x-y‖ := by
    have he := (norm_sub_le _ _).trans (add_le_add hi ho)
    refine le_trans ?_ (show ε+ε ≤ a*‖x-y‖ by
      linarith [mul_le_mul_of_nonneg_left hs.2 hz])
    convert he using 2
    rw [map_sub,Complex.ofReal_add]
    module
  obtain ⟨l,hl,hl'⟩ := nearby_level hh (by linarith [hs.1]) hz hp
  obtain ⟨u,hu,hu'⟩ := nearby_level hh (by linarith [hs.2]) hz hm
  refine ⟨l,u,?_,hl,hu,hl',hu',?_⟩
  · linarith [(abs_le.mp hl').2,(abs_le.mp hu').1]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl').1,(abs_le.mp hl').2,
    (abs_le.mp hu').1,(abs_le.mp hu').2]

end Qatlib.Papers.WongMultimark16.Search.Physical
