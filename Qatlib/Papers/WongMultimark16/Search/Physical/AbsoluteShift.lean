/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.EnergyCenters
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing purported absolute energies against the same eigenstate directions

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
variable {β r ω : ℝ}


/-- Two sufficiently close nonzero eigenvectors of a Hermitian matrix
must have the same energy. -/
theorem equal_energy (hh : H.IsHermitian) (hu : op H u = (a:ℂ) • u)
    (hv : op H v = (b:ℂ) • v) (hc : ‖u-v‖ < ‖u‖) : a = b := by
  have hn : ⟪u,v⟫_ℂ ≠ 0 := by
    intro he
    have hs := norm_inner_le_norm (𝕜 := ℂ) u (u-v)
    rw [inner_sub_right,he,sub_zero,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hs
    exact hc.not_ge (le_of_mul_le_mul_left hs ((norm_nonneg _).trans_lt hc))
  have he := test_hermitian hh v u
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hn he)

/-- A direction with norm at least one cannot support disjoint
energy neighborhoods at accuracy 1/4. -/
theorem Mode.overlap (h : Mode H E a (1/4) x) (h' : Mode H q b (1/4) x)
    (hh : H.IsHermitian) (hx : 1 ≤ ‖x‖) : |E-q| < a+b := by
  obtain ⟨e,u,he,_,hu,h₁⟩ := h
  obtain ⟨f,v,hf,_,hv,h₂⟩ := h'
  have hc : ‖u-v‖ < ‖u‖ := by
    rw [norm_sub_rev] at h₂
    have hy := norm_le_norm_sub_add x u
    rw [norm_sub_rev] at hy
    linarith [norm_sub_le_norm_sub_add_norm_sub u x v]
  obtain rfl := equal_energy hh hu hv hc
  rw [abs_sub_comm] at he
  exact (abs_sub_le E e q).trans_lt (add_lt_add he hf)

/-- It suffices that one of the two reference states be normalized.
At least one of the sum and difference has norm at least one. -/
theorem Directions.overlap (h : Directions H E δ a (1/4) x y)
    (h' : Directions H q δ b (1/4) x y) (hh : H.IsHermitian) (hx : ‖x‖ = 1) :
    |E-q| < a+b := by
  have he := norm_add_le (x+y) (x-y)
  rw [show x+y+(x-y) = (2:ℂ) • x by module,norm_smul,Complex.norm_ofNat,hx] at he
  by_cases hs : 1 ≤ ‖x+y‖
  · simpa only [sub_sub_sub_cancel_right] using h.1.overlap h'.1 hh hs
  simpa only [add_sub_add_right_eq_sub] using h.2.overlap h'.2 hh (by linarith)

end Qatlib.Papers.WongMultimark16.Search.Physical
