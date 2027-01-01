/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Relative
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The failure persists for a relative phase and an actual infinite Lie basis
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge
open MeasureTheory
open scoped ContDiff



open UniformSpace (Completion)

/-- Even after optimizing the global phase, every sequence of at
most four physical gates has error at least 9/100 at the indicated
input. -/
theorem phase_far (w : List (Gate (Completion Packet))) (hw : ∀ G ∈ w, Allowed G)
    (hn : w.length ≤ 4) {U : ℝ → Gate (Completion Packet)} (hU : Generated total.gen U)
    (c : ℂ) (hc : ‖c‖ = 1) :
    9/100 ≤ ‖c • U (Real.pi/2) (mixed : Completion Packet) - product w (mixed : Completion Packet)‖ := by
  obtain ⟨s,hs⟩ := list_close w hw
  have hd := hs mixed
  rw [mixed_norm,mul_one] at hd
  have he : 1/4 ≤ ‖c • U (Real.pi/2) (mixed : Completion Packet) -
      (translation s mixed : Completion Packet)‖ := by
    rw [hU.agrees,← Completion.coe_smul,← Completion.coe_sub,Completion.norm_coe]
    exact mixed_far c hc s
  have hl : (w.length : ℝ) ≤ 4 := by exact_mod_cast hn
  rw [← sub_add_sub_cancel _ (product w (mixed : Completion Packet))] at he
  linarith only [he.trans (norm_add_le _ _),hd,hl]

/-- The zeroth bracket profile is nontrivial. The two generators
cannot both annihilate the input because their sum changes one
of the two separated components. -/
theorem active_nonzero : ∃ g ∈ pair, 0 < ‖g.gen mixed‖ := by
  by_contra! h
  have ha : drift.gen mixed = 0 :=
    norm_eq_zero.mp (le_antisymm (h drift (by simp [pair])) (norm_nonneg _))
  have hb : back.gen mixed = 0 :=
    norm_eq_zero.mp (le_antisymm (h back (by simp [pair])) (norm_nonneg _))
  have ht : total.gen mixed = 0 := by rw [total_sum,LinearMap.add_apply,ha,hb,zero_add]
  rw [mixed,← Complex.coe_smul,map_smul,map_add,input_inside.generator,remote_silent.trivial.1,
    add_zero] at ht
  have hp : 0 < ‖input + remote‖ := lt_of_lt_of_le zero_lt_one sum_norm.1
  have hx := congrArg norm ht
  rw [norm_smul,norm_smul,Complex.norm_I,input_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_one,norm_zero] at hx
  exact (inv_pos.mpr hp).ne' hx

/-- At p=r=1 and precision 1/20 the full convergent budget is zero,
but even the relaxed, global-phase-insensitive version of the
existential word guarantee fails on a normalized packet. -/
theorem relative_obstruction :
    let t := Real.pi/2
    let ε : ℝ := 1/20
    let N := 2*pair.length*5^(1-1 : ℕ)
    ‖mixed‖ = 1 ∧ 0 < t ∧ 0 < ε ∧ N = 4 ∧
    Converges 2 N 1 t (maximum pair total mixed t) ∧
    budget 2 N 1 t (maximum pair total mixed t) ≤ ε ∧
    (∃ U, Generated total.gen U) ∧
    ∀ U, Generated total.gen U →
      ¬ ∃ (w : List (Gate (Completion Packet))) (c : ℂ),
        w.length = N ∧ (∀ G ∈ w, Allowed G) ∧ ‖c‖ = 1 ∧
          ‖c • U t (mixed : Completion Packet) - product w (mixed : Completion Packet)‖ ≤ ε := by
  have hz (i : ℕ) := mixed_profile (Real.pi/2) (show 0 < 2+i by omega)
  refine ⟨mixed_norm,by positivity,by norm_num,rfl,?_,?_,⟨_,total.generated⟩,?_⟩
  · simp [Converges,hz]
  · simp [budget,hz]
  rintro U hU ⟨w,c,hw,ha,hc,he⟩
  exact (show (1:ℝ)/20 < 9/100 by norm_num).not_ge
    ((phase_far w ha (show w.length ≤ 4 from hw.le) hU c hc).trans he)

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
