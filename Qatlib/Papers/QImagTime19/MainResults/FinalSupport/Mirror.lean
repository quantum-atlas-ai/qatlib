/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Setup

@[expose] public section

/-!
# Two matching observables on opposite sides of a cut

A Hermitian unitary preserving one marginal can be mirrored on the
other register. The proof uses fixed-register purification and the
Hermitian part of the aligning unitary, with no additional space.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Mirror

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
open Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment
open Qatlib.Papers.QImagTime19.MainResults.OutsideTest

variable {ι E D : Type} [Fintype ι] [Fintype E] [Fintype D]
    [DecidableEq ι] [DecidableEq E] [DecidableEq D] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
private theorem average (U : Matrix ι ι ℂ) (ψ : State ι) :
    act (observable U) ψ = (1 / 2 : ℂ) • (act U ψ + act Uᴴ ψ) := by
  ext i
  simp [act, observable, Complex.real_smul, Matrix.smul_mulVec, Matrix.add_mulVec]

/-- Equal environment marginals allow exact alignment on the other
register, using no larger purifying system. -/
theorem match_state (e : ι ≃ E × D) {ψ φ : State ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (he : marginal e ψ = marginal e φ) :
    ∃ V ∈ Matrix.unitaryGroup D ℂ, act (lift e V) φ = ψ := by
  obtain ⟨_,⟨V,hV,rfl⟩,_,hb⟩ := align e hψ hφ
  unfold marginal at he
  rw [he, traceDist, sub_self,same_norm,Matrix.traceNorm_zero] at hb
  exact ⟨V,hV,(sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (ψ - act (lift e V) φ)]) (norm_nonneg _)))).symm⟩

/-- The Hermitian part of the aligning gate acts exactly like the
original observable on the chosen state and has norm at most one. -/
theorem mirror (e : ι ≃ E × D) {ψ : State ι} (hψ : ‖ψ‖ = 1)
    {A : Matrix E E ℂ} (ha : A.IsHermitian) (hu : A ∈ Matrix.unitaryGroup E ℂ)
    (hm : A * marginal e ψ * Aᴴ = marginal e ψ) :
    ∃ B : Matrix D D ℂ, (lift e B).IsHermitian ∧ ‖lift e B‖ ≤ 1 ∧
      act (lift e B) ψ = act (exterior e A) ψ := by
  have he : exterior e A ∈ Matrix.unitaryGroup ι ℂ := lift_unitary _ hu
  have hs : exterior e A * exterior e A = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp he
    rwa [Matrix.star_eq_conjTranspose,exterior,lift_adjoint,ha.eq] at h
  have hv : marginal e (act (exterior e A) ψ) = marginal e ψ := by
    rw [marginal,outside_action,reduced,Matrix.conjTranspose_mul]
    simpa only [marginal,reduced,Matrix.mul_assoc] using hm
  obtain ⟨V,hV,heq⟩ := match_state e ((norm_act_unitary he _).trans hψ) hψ hv
  have hu' := lift_unitary e hV
  have ht : act (lift e V) (act (exterior e A) ψ) = ψ := by
    rw [← act_mul,← (FilterIdentity.disjoint e A V).eq,act_mul,heq,← act_mul,hs,act_one]
  have hb : act (lift e V)ᴴ ψ = act (exterior e A) ψ := by
    have h := congrArg (act (lift e V)ᴴ) ht
    rw [← act_mul,← Matrix.star_eq_conjTranspose,Matrix.mem_unitaryGroup_iff'.mp hu',
      act_one, Matrix.star_eq_conjTranspose] at h
    exact h.symm
  have hm' : lift e (observable V) = observable (lift e V) :=
    lift_observable (e.trans (Equiv.prodComm _ _)) V
  refine ⟨observable V,?_,?_,?_⟩
  · rw [hm']
    exact hermitian _
  · rw [hm',observable,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have h := norm_add_le (lift e V) (lift e V)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose,CStarRing.norm_of_mem_unitary hu'] at h
    linarith
  · rw [hm',average,heq,hb,← two_smul ℂ,smul_smul]
    norm_num

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Mirror
