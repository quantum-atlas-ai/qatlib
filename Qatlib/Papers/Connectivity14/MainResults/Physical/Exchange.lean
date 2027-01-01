/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Approximate transfer between two vectors on the full graph

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- A pair of approximate exchange equations suffices for coherent
transfer. In particular no orthogonality, invariant subspace, or
a priori assumption on the rest of the spectrum is required. -/
theorem exchange (hh : H.IsHermitian) (ht : 0 ≤ t) (hd : δ*t = Real.pi/2)
    (h₀ : ‖op H u - (E:ℂ) • u + (δ:ℂ) • v‖ ≤ ε)
    (h₁ : ‖op H v - (E:ℂ) • v + (δ:ℂ) • u‖ ≤ ε) :
    ‖walk H t u - (phase E t * Complex.I) • v‖ ≤ 2*t*ε := by
  have hplus : ‖op H (u+v) - ((E-δ:ℝ):ℂ) • (u+v)‖ ≤ ε+ε := by
    have he : op H (u+v) - ((E-δ:ℝ):ℂ) • (u+v) =
        (op H u - (E:ℂ) • u + (δ:ℂ) • v) + (op H v - (E:ℂ) • v + (δ:ℂ) • u) := by
      rw [map_add,Complex.ofReal_sub]
      module
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add h₀ h₁)
  have hminus : ‖op H (u-v) - ((E+δ:ℝ):ℂ) • (u-v)‖ ≤ ε+ε := by
    have he : op H (u-v) - ((E+δ:ℝ):ℂ) • (u-v) =
        (op H u - (E:ℂ) • u + (δ:ℂ) • v) - (op H v - (E:ℂ) • v + (δ:ℂ) • u) := by
      rw [map_sub,Complex.ofReal_add]
      module
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add h₀ h₁)
  have hp := approximate hh ht hplus
  have hm := approximate hh ht hminus
  rw [(phases E hd).1] at hp
  rw [(phases E hd).2] at hm
  have ha := (norm_add_le _ _).trans (add_le_add hp hm)
  let c := phase E t * Complex.I
  have he : walk H t (u+v) - c • (u+v) + (walk H t (u-v) - (-c) • (u-v)) =
      (2:ℂ) • (walk H t u - c • v) := by
    rw [map_add,map_sub]
    module
  rw [he,norm_smul,Complex.norm_ofNat] at ha
  change ‖walk H t u - c • v‖ ≤ _
  linarith only [ha]

end Qatlib.Papers.Connectivity14.MainResults.Physical
