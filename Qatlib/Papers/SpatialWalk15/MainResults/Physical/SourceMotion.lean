/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ReturnState
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing free and marked evolution from the same input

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
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral


/-- The amplitude change restricted to a chosen test vector. -/
def changeAt (H : Matrix V V ℂ) (i : V) (s y : EuclideanSpace ℂ V) (T : ℝ) :=
  ⟪y,walk (H-mark i) T s - walk H T s⟫_ℂ

/-- The free occupation integrated up to the common stopping time. -/
def occupation (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V) (i : V) (T : ℝ) :=
  ∫ r in (0:ℝ)..T, ‖⟪ket i,walk H r s⟫_ℂ‖^2

/-- The time-integrated squared matrix element of the marked evolution. -/
def response (A : Matrix V V ℂ) (i : V) (y : EuclideanSpace ℂ V) (T : ℝ) :=
  ∫ r in (0:ℝ)..T, ‖⟪y,walk A r (ket i)⟫_ℂ‖^2

/-- Continuity of a finite Hamiltonian trajectory. -/
theorem trajectory (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V) :
    Continuous fun r => walk H r s :=
  continuous_iff_continuousAt.mpr fun r => (state_velocity H s r).continuousAt

/-- Differentiating the overlap cancels the common driver. -/
theorem overlap_derivative (hh : H.IsHermitian) (i : V) (s u : EuclideanSpace ℂ V) (r : ℝ) :
    HasDerivAt (fun t => ⟪walk (H-mark i) t u,walk H t s⟫_ℂ)
      (-Complex.I * ⟪ket i,walk H r s⟫_ℂ * ⟪walk (H-mark i) r u,ket i⟫_ℂ) r := by
  have ha := hh.sub (mark_hermitian i)
  have he := HasDerivAt.inner ℂ (state_velocity (H-mark i) u r) (state_velocity H s r)
  rw [inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg,
    ← commute_walk,← commute_walk,test_hermitian ha,map_sub,_root_.sub_apply,
    mark_value,inner_sub_right,inner_smul_right] at he
  rw [read_ket]
  convert he using 1
  ring

/-- Two consecutive evolutions compose by addition of times. -/
theorem consecutive (H : Matrix V V ℂ) (t r : ℝ) (x : EuclideanSpace ℂ V) :
    walk H t (walk H r x) = walk H (t+r) x := by
  rw [walk,walk,walk,hamiltonianEvolution_add,map_mul]
  rfl

/-- Zero elapsed time leaves the input unchanged. -/
theorem start (H : Matrix V V ℂ) (x : EuclideanSpace ℂ V) : walk H 0 x = x := by
  rw [walk,hamiltonianEvolution_zero,map_one]
  rfl

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
