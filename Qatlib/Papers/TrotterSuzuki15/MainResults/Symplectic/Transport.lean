/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong conjugation by finite Lie transport
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- Multiplying a strongly differentiable orbit by an observable
whose coefficients are differentiable in a finite Lie family. -/
theorem varying (h : Stable g H) (v : D) {c : ℝ → Vector J} {d : Vector J} {t : ℝ}
    (hc : HasDerivAt c d t) :
    HasDerivAt (fun s => decode H (c s) (g.act s v))
      (decode H (c t) (g.gen (g.act t v)) + decode H d (g.act t v)) t := by
  have hi (i : J) (_ : i ∈ Finset.univ) := (hasDerivAt_pi.mp hc i).smul (h.compatible i v t)
  simpa only [decode_apply,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_add_distrib]
    using! HasDerivAt.fun_sum hi

/-- Coefficient dynamics with a constant finite matrix. The zero
dimensional case is included. -/
theorem evolve (A : Vector J →L[ℝ] Vector J) (x : Vector J) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x)
      (A (NormedSpace.exp (t • A) x)) t := by
  simpa only [map_zero,add_zero] using!
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)

/-- The finite matrix exponential along a real line is continuously
differentiable in its duration. -/
theorem smooth (A : Vector J →L[ℝ] Vector J) :
    ContDiff ℝ 1 (fun s : ℝ => NormedSpace.exp (s • A)) := by
  have hd := differentiable_exp_smul_const ℝ A
  refine contDiff_one_iff_deriv.mpr ⟨hd,?_⟩
  rw [show deriv (fun s : ℝ => NormedSpace.exp (s • A)) =
    fun s : ℝ => A * NormedSpace.exp (s • A) from
    funext fun s => (hasDerivAt_exp_smul_const' A s).deriv]
  exact continuous_const.mul hd.continuous

/-- Transport by the actual group equals transport by its finite
commutator matrix. The proof differentiates the inverse frame on
the common domain and never exponentiates an unbounded operator. -/
theorem transport (h : Stable g H) {A : Vector J →L[ℝ] Vector J}
    (ha : ∀ x, decode H (A x) = ad g.gen (decode H x)) (x : Vector J) (t : ℝ) :
    conjugate g t (decode H x) = decode H (NormedSpace.exp (t • A) x) := by
  let c := fun s : ℝ => NormedSpace.exp (s • A) x
  have step (v : D) (s : ℝ) :
      HasDerivAt (fun a => g.act (-a) (decode H (c a) (g.act a v))) 0 s := by
    have he := g.inverse_moving (varying h v (evolve A x s))
    rw [ha] at he
    simpa only [ad,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,
      Module.End.mul_apply,add_sub_cancel,sub_self,map_zero] using! he
  have move (v : D) : g.act (-t) (decode H (c t) (g.act t v)) = decode H x v := by
    apply agree (d := fun _ => 0) (step v) (fun s => hasDerivAt_const s (decode H x v)) _ t
    simp only [c,neg_zero,g.zero,zero_smul,NormedSpace.exp_zero,one_apply_eq_self]
  apply LinearMap.ext
  intro v
  have hv := congrArg (g.act t) (move (g.act (-t) v))
  rw [← g.add,add_neg_cancel,g.zero,← g.add,add_neg_cancel,g.zero] at hv
  exact hv.symm

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
