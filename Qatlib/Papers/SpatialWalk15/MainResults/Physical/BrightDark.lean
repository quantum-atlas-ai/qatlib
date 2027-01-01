/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CommunicationFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A three-site estimate using the bright and dark combinations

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay move_weight stay_bound oscillation)

/-- The three desired actions for a chain with two equivalent endpoints.
The frame has already removed the common energy. -/
def ChainTest (H : Matrix V V ℂ) (x z y : EuclideanSpace ℂ V) (a η : ℝ) :=
  ‖op H x + (a:ℂ) • z‖ ≤ η ∧ ‖op H y + (a:ℂ) • z‖ ≤ η ∧
    ‖op H z + (a:ℂ) • (x+y)‖ ≤ η

/-- Combined residual in the symmetric direction. -/
theorem ChainTest.bright (h : ChainTest H x z y a η) :
    ‖op H (x+y) + ((Real.sqrt 2*a:ℝ):ℂ) • ((Real.sqrt 2:ℂ) • z)‖ ≤ 2*η := by
  have he : ((Real.sqrt 2*a:ℝ):ℂ) * (Real.sqrt 2:ℂ) = 2*(a:ℂ) := by
    rw [← Complex.ofReal_mul,mul_right_comm,← sq,Real.sq_sqrt (by norm_num),
      Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [map_add,← mul_smul,he]
  have hu : op H x + op H y + (2*(a:ℂ)) • z =
      (op H x + (a:ℂ) • z) + (op H y + (a:ℂ) • z) := by module
  rw [hu]
  exact (norm_add_le _ _).trans ((add_le_add h.1 h.2.1).trans_eq (by ring))

/-- The middle excitation couples to the bright combination. -/
theorem ChainTest.middle (h : ChainTest H x z y a η) :
    ‖op H ((Real.sqrt 2:ℂ) • z) + ((Real.sqrt 2*a:ℝ):ℂ) • (x+y)‖ ≤ 2*η := by
  rw [map_smul,Complex.ofReal_mul,mul_smul,← smul_add,scale_norm,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) h.2.2 (norm_nonneg _) (by norm_num)

/-- The antisymmetric direction is stationary up to its residual. -/
theorem ChainTest.dark (h : ChainTest H x z y a η) (hh : H.IsHermitian) (ht : 0 ≤ t) :
    ‖walk H t (x-y) - (x-y)‖ ≤ t*(2*η) := by
  have hz : ‖op H (x-y) - ((0:ℝ):ℂ) • (x-y)‖ ≤ 2*η := by
    rw [Complex.ofReal_zero,zero_smul,sub_zero,map_sub]
    have he := (norm_sub_le _ _).trans (add_le_add h.1 h.2.1)
    rw [add_sub_add_right_eq_sub] at he
    linarith
  simpa [phase] using approximate hh ht hz

/-- Full predicted three-ray trajectory. The endpoints are x and y,
and z denotes the middle state. -/
def tripleWave (x z y : EuclideanSpace ℂ V) (a t : ℝ) :=
  ((stay (Real.sqrt 2*a) t + 1)/2) • x +
    ((stay (Real.sqrt 2*a) t - 1)/2) • y +
    (move (Real.sqrt 2*a) t * (Real.sqrt 2:ℂ)/2) • z

/-- The exact full-space evolution stays close to the predicted
trajectory whenever the three trial equations have small errors. -/
theorem ChainTest.evolution (h : ChainTest H x z y a η) (hh : H.IsHermitian) (ht : 0 ≤ t) :
    ‖walk H t x - tripleWave x z y a t‖ ≤ 3*t*η := by
  have hb := oscillation hh ht h.bright h.middle
  have hd := h.dark hh ht
  have hs := (norm_add_le _ _).trans (add_le_add hb hd)
  have he : walk H t (x+y) - (stay (Real.sqrt 2*a) t • (x+y) +
      move (Real.sqrt 2*a) t • ((Real.sqrt 2:ℂ) • z)) + (walk H t (x-y) - (x-y)) =
      (2:ℂ) • (walk H t x - tripleWave x z y a t) := by
    rw [map_add,map_sub,tripleWave]
    module
  rw [he,norm_smul,Complex.norm_ofNat] at hs
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
