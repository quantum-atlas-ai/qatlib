/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.KineticBox
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Connecting the ordered gap on the graph to the affine evolution theorem

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

open Qatlib.Papers.AdiabVsAnn02.MainResults (lowTwoGapD lowTwoGap)

/-- The physical complex Hamiltonian, without any rescaling of time. -/
def operator (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :=
  lift (pathOp G W s)

/-- The constant operator velocity in normalized time. -/
def velocity (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :=
  lift (diagonal W) - lift (G.lapMatrix ℝ)

/-- Complexification of the real path gives exactly the affine pencil. -/
theorem affine (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :
    lift (G.lapMatrix ℝ)+s • velocity G W = operator G W s := by
  have he : pathOp G W s = G.lapMatrix ℝ + s • (diagonal W - G.lapMatrix ℝ) := by
    ext i j
    simp only [pathOp,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  rw [operator,he,lift_add,lift_scale,lift_sub,velocity]

/-- Continuity of the complex Hamiltonian on the full time axis. -/
theorem regular (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) :
    Continuous (operator G W) := by
  have e : operator G W = fun s => lift (G.lapMatrix ℝ)+s • velocity G W :=
    funext fun s => (affine G W s).symm
  rw [e]
  fun_prop

/-- Every interpolated operator is self-adjoint. -/
theorem self (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :
    IsSelfAdjoint (operator G W s) := lift_self (path_real G W s)

/-- The derivative norm used in (81) is controlled after the scalar shift. -/
theorem velocity_norm [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 ≤ d) (hx : AtLeast W x d) :
    ‖velocity G (relative W x)‖ ≤ width W + 2*G.maxDegree :=
  (norm_sub_le _ _).trans (add_le_add (potential_norm hd hx) (kinetic_norm G))

/-- Equality of the two Hamiltonian matrices up to the time-dependent scalar. -/
theorem translate (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (x : V) (s : ℝ) :
    pathOp G (relative W x) s = pathOp G W s + (-(s*W x)) • (1 : Matrix V V ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [pathOp,Matrix.add_apply,Matrix.smul_apply,diagonal_apply_eq,
      smul_eq_mul,relative,Matrix.one_apply_eq]
    ring
  · simp [pathOp,h]

variable [Nontrivial V]

/-- An energy translation preserves the full physical gap, also at the endpoints. -/
theorem translated_gap (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (x : V) (s : ℝ) : pathGap G (relative W x) s = pathGap G W s := by
  have he := gap_affine (path_real G (relative W x) s) (path_real G W s)
    (a := -(s*W x)) (show (0:ℝ) ≤ 1 from zero_le_one) (fun u => by
      rw [translate]
      simp only [qform,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
        smul_eq_mul,one_mul])
  rwa [one_mul] at he

/-- Agreement of the two ordered matrix gap conventions, with multiplicity. -/
theorem gap_eq (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (s : ℝ) :
    lowTwoGapD _ (path_real G W s) = pathGap G W s := by
  have hc : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [lowTwoGapD,dite_eq_left hc,lowTwoGap,pathGap,second,low]
  simp only [Matrix.IsHermitian.eigenvalues,nextIndex,bottomIndex,ordering,
    Equiv.symm_apply_apply]

/-- The full complex evolution from an ordered gap on the physical interval. -/
def linear (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ) (hg : 0 < g)
    (h : ∀ s ∈ Icc (0:ℝ) 1, g ≤ pathGap G W s) :
    Data (EuclideanSpace ℂ V) where
  A := lift (G.lapMatrix ℝ)
  B := velocity G W
  g := g
  self s := by rw [affine]; exact self G W s
  isolated := by
    intro s hs
    rw [affine]
    exact isolate (path_real G W s) Fintype.one_lt_card hg ((h s hs).trans_eq (gap_eq _ _ _).symm)

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
