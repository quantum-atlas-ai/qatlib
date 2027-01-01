/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFreeze
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of a Lipschitz observable along two Schrödinger paths
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable {H J : ℝ → (E →L[ℂ] E)} {Q : E →L[ℂ] E} {s T : ℝ}


variable {a b L : ℝ}

omit [Nontrivial E] in
/-- Transport of a time-dependent observable between two exact
evolutions. The Lipschitz term has no factor of the run duration.
Only the mismatch between generators pays that factor. -/
theorem observable (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (jc : Continuous J) (jh : ∀ t, IsSelfAdjoint (J t)) (hab : a ≤ b)
    {P : ℝ → (E →L[ℂ] E)} (hT : 0 < T)
    (hl : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖P t-P s‖ ≤ 3*‖t-s‖)
    (hm : ∀ t ∈ Icc a b, ‖H t*P t-P t*J t‖ ≤ L) :
    ‖link H J (P b) T b-link H J (P a) T a‖ ≤ (3+T*L)*(b-a) := by
  have hp : LipschitzOnWith 3 P (Icc a b) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    simpa using hl
  have hcont : ContinuousOn (fun t => link H J (P t) T t) (Icc a b) :=
    ((continuous_U hc T).star.continuousOn.mul hp.continuousOn).mul
      (continuous_U jc T).continuousOn
  refine frozen_bound (F := fun t => link H J (P t) T t) hab hcont ?_
  intro x hx
  refine ⟨link H J (P x) T,_,link_derivative hc hh jc _ _ _,?_,rfl,?_⟩
  · rw [CStarRing.norm_mul_mem_unitary _ (unitary_U jc jh T x),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (unitary_U hc hh T x)),
      norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hm x ⟨hx.1,hx.2.le⟩) hT.le
  · intro z hz
    rw [link,link,← sub_mul,← mul_sub]
    exact (link_norm hc hh jc jh (P z-P x) T z).trans_le (hl z hz x ⟨hx.1,hx.2.le⟩)

omit [Nontrivial E] in
/-- A mixed transport bound controls the norm of the observed
physical state at both ends of the interval. -/
theorem observable_state (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (jc : Continuous J) (jh : ∀ t, IsSelfAdjoint (J t)) (hab : a ≤ b)
    {P : ℝ → (E →L[ℂ] E)} (hT : 0 < T)
    (hl : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖P t-P s‖ ≤ 3*‖t-s‖)
    (hm : ∀ t ∈ Icc a b, ‖H t*P t-P t*J t‖ ≤ L)
    {v : E} (hv : ‖v‖ = 1) :
    ‖P a (state J T v a)‖ - (3+T*L)*(b-a) ≤ ‖P b (state J T v b)‖ := by
  have hu (t : ℝ) : ‖link H J (P t) T t v‖ = ‖P t (state J T v t)‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem (unitary_U hc hh T t)) _
  rw [← hu,← hu b]
  have h := observable hc hh jc jh hab hT hl hm
  have he := (link H J (P b) T b-link H J (P a) T a).le_opNorm v
  rw [hv,mul_one,_root_.sub_apply,norm_sub_rev] at he
  exact sub_le_comm.mp ((norm_sub_norm_le _ _).trans (he.trans h))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
