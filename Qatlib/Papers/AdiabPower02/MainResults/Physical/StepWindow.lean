/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.OrderedPath
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.TimeOrderedConsumers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A constant Hamiltonian confined to one time window

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

namespace Grid

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered (orderedEvolution_constant_hamiltonian)
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Topology
variable {A B : Matrix I I ℂ} {r j : ℕ}

/-- Time at which this slice is sampled, held fixed outside the window. -/
def clamp (a b t : ℝ) := min (max t a) b

/-- Unitary evolution during a single interval, identity beforehand,
constant after the right endpoint. -/
def slice (A : Matrix I I ℂ) (a b t : ℝ) :=
  orderedEvolution (fun _ => Complex.I • A) a (clamp a b t)

/-- The closed-window propagator is absolutely continuous on the whole run. -/
theorem regular (A : Matrix I I ℂ) (hab : a ≤ b) (T : ℝ) :
    AbsolutelyContinuousOnInterval (slice A a b) 0 T := by
  let u := orderedEvolution (fun _ => Complex.I • A) a
  have hd (t : ℝ) : HasDerivAt u (-(Complex.I • A * u t)) t :=
    orderedEvolution_hasDerivAt _ continuous_const _ _
  have he : Differentiable ℝ u := fun _ => (hd _).differentiableAt
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_one_iff_deriv]
    refine ⟨he,?_⟩
    rw [show deriv u = fun t => -(Complex.I • A * u t) from funext fun t => (hd t).deriv]
    exact (continuous_const.mul he.continuous).neg
  obtain ⟨K,hK⟩ := hu.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc a b) isCompact_Icc
  have hc : LipschitzWith 1 (clamp a b) := (LipschitzWith.id.max_const a).min_const b
  have hm : MapsTo (clamp a b) (uIcc 0 T) (Icc a b) := fun _ _ =>
    ⟨le_min (le_max_right _ _) hab,min_le_right _ _⟩
  exact hK.comp_absolutelyContinuousOnInterval hm hc.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Nothing has happened before the left endpoint. -/
theorem before (A : Matrix I I ℂ) (hab : a ≤ b) (ht : t ≤ a) : slice A a b t = 1 := by
  rw [slice,clamp,max_eq_right ht,min_eq_left hab,orderedEvolution_self]

/-- The accumulated gate is a single exact exponential. -/
theorem finished (A : Matrix I I ℂ) (ht : b ≤ t) :
    slice A a b t = HamiltonianEvolution A (b-a) := by
  rw [slice,clamp,min_eq_right (ht.trans (le_max_left _ _)),orderedEvolution_constant_hamiltonian]

/-- Derivative in the active interval. -/
theorem active (A : Matrix I I ℂ) (ht : t ∈ Ioo a b) :
    HasDerivAt (slice A a b) (-(Complex.I • (A * slice A a b t))) t := by
  have h := orderedEvolution_hasDerivAt (fun _ => Complex.I • A) continuous_const a t
  rw [smul_mul_assoc] at h
  have hc (u : ℝ) (hu : u ∈ Ioo a b) :
      slice A a b u = orderedEvolution (fun _ => Complex.I • A) a u := by
    rw [slice,clamp,max_eq_left hu.1.le,min_eq_left hu.2.le]
  rw [hc t ht]
  exact h.congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr ⟨_,Ioo_mem_nhds ht.1 ht.2,hc⟩)

end Grid

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
