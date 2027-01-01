/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Rebase
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Indirect transitions in the four-dimensional first-order example

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

open Qatlib.Foundations.PureStateMath

variable {A : Matrix (Fin 4) (Fin 4) ℂ} {x : EuclideanSpace ℂ (Fin 4)}
  {i j : Fin 4} {T : ℝ}

/-- The time derivative of a specified amplitude, with the generator
applied before propagation. -/
theorem velocity (A : Matrix (Fin 4) (Fin 4) ℂ) (x : EuclideanSpace ℂ (Fin 4))
    (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => walk A s x i)
      (-Complex.I * walk A t (op A x) i) t := by
  let p : EuclideanSpace ℂ (Fin 4) →L[ℂ] ℂ := EuclideanSpace.proj i
  exact (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (state_velocity A x t)

private theorem next_zero (hz : ∀ t ∈ Ioo 0 T, walk A t x i = 0) :
    ∀ t ∈ Ioo 0 T, walk A t (op A x) i = 0 := by
  intro t ht
  have he : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 t] (fun s => walk A s x i) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hz s hs).symm
  have hd := ((velocity A x i t).congr_of_eventuallyEq he).unique (hasDerivAt_const t (0:ℂ))
  exact (mul_eq_zero.mp hd).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- A nonzero cubic matrix element suffices to rule out exactly zero
transfer throughout any initial open time interval. -/
theorem path {A : Matrix (Fin 4) (Fin 4) ℂ} (h : (A^3) i j ≠ 0) (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, 0 < ‖walk A t (ket j) i‖^2 := by
  by_contra! hc
  have hz : ∀ t ∈ Ioo 0 T, walk A t (ket j) i = 0 := by
    intro t ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hc t ht) (sq_nonneg _)))
  let v := op A (op A (op A (ket j)))
  have hv : (fun s => walk A s v i) =ᶠ[𝓝[>] (0:ℝ)] (fun _ => (0:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)]
      with t h₁ h₂
    exact next_zero (next_zero (next_zero hz)) t ⟨h₁,h₂⟩
  have he := tendsto_nhds_unique_of_eventuallyEq
    ((velocity A v i 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hv
  rw [walk,hamiltonianEvolution_zero,map_one] at he
  apply h
  rw [← Layers.point (A^3) i j, pow_succ,pow_two,map_mul,map_mul]
  exact he

/-- At the crude rate, Figure 6c has a genuine nonzero transition
from the last layer to the first at arbitrarily small positive times. -/
theorem indirect_flow {m : ℝ} (hm : 0 < m) (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, 0 < ‖walk (cx (old (1/(3*m)) m)) t (ket 3) 0‖^2 := by
  apply path _ hT
  rw [pow_succ,pow_two,← cx_mul,← cx_mul,← pow_two,← pow_succ]
  change ((old (1/(3*m)) m ^ 3) 0 3:ℂ) ≠ 0
  exact_mod_cast third_order hm

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
