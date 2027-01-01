/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adding commuting generators and changing the frame of a pulse
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {g h : Flow D} {Y : Operator D}

/-- Moving an algebraic generator past a pulse introduces its
actual conjugation on the invariant domain. -/
theorem carry (g : Flow D) (t : ℝ) (Y : Operator D) (v : D) :
    g.act t (Y v) = conjugate g t Y (g.act t v) := by
  rw [conjugate_apply,g.cancel]

/-- A commuting skew observable intertwines every signed pulse. -/
theorem intertwined (hy : Skew Y) (hz : ad g.gen Y = 0) (t : ℝ) (v : D) :
    g.act t (Y v) = Y (g.act t v) := by rw [carry,fixed hy hz]

/-- Vanishing commutator on the invariant domain suffices for
the two entire unitary groups to commute. -/
theorem groups_commute (hz : ad g.gen h.gen = 0) (t s : ℝ) (v : D) :
    g.act t (h.act s v) = h.act s (g.act t v) := by
  let F := ((g.act t).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hd (u : ℝ) : HasDerivAt (fun r => h.act (-r) (g.act t (h.act r v))) 0 u := by
    have he : HasDerivAt (fun r => g.act t (h.act r v)) (g.act t (h.act u (h.gen v))) u :=
      F.hasFDerivAt.comp_hasDerivAt _ (h.velocity v u)
    have hh := h.inverse_moving he
    rwa [← h.commutes,intertwined h.skew hz,sub_self,map_zero] at hh
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) s 0
  rw [neg_zero,h.zero,h.zero] at he
  have hc := congrArg (h.act s) he
  rwa [← h.add,add_neg_cancel,h.zero] at hc

/-- The identity group with zero generator. -/
def trivialFlow (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D] : Flow D where
  gen := 0
  act _ := LinearIsometryEquiv.refl ℂ D
  zero := fun _ => rfl
  add := fun _ _ _ => rfl
  origin := fun v => hasDerivAt_const 0 v

/-- Commuting domain flows generate their sum by pointwise
composition of their actual real-time actions. -/
def combine (g h : Flow D) (hz : ad g.gen h.gen = 0) : Flow D where
  gen := g.gen + h.gen
  act t := (h.act t).trans (g.act t)
  zero := by intro v;rw [LinearIsometryEquiv.trans_apply,h.zero,g.zero]
  add := by
    intro s t v
    simp only [LinearIsometryEquiv.trans_apply,g.add,h.add]
    rw [groups_commute hz t s]
  origin := by
    intro v
    have he := g.moving (h.origin v)
    rw [h.zero,g.zero,add_comm] at he
    exact he

/-- A fixed frame maps the physical group to the group of any
algebraic generator satisfying the stated intertwining equation. -/
def inFrame (g : Flow D) (U : Gate D) (Y : Operator D)
    (hU : ∀ v, U (g.gen v) = Y (U v)) : Flow D where
  gen := Y
  act t := (U.symm.trans (g.act t)).trans U
  zero := by intro v;simp only [LinearIsometryEquiv.trans_apply,g.zero,U.apply_symm_apply]
  add := by
    intro s t v
    simp only [LinearIsometryEquiv.trans_apply,U.symm_apply_apply,g.add]
  origin := by
    intro v
    let F := (U.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
    have hh : HasDerivAt (fun t => U (g.act t (U.symm v))) (U (g.gen (U.symm v))) 0 :=
      F.hasFDerivAt.comp_hasDerivAt _ (g.origin _)
    rwa [hU,U.apply_symm_apply] at hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
