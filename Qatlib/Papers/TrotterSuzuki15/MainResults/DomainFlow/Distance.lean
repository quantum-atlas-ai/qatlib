/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Commutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A length-four obstruction for all possible real-time pulse sequences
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

/-- The most general single-factor interface of (3) for this sum.
Every real duration is allowed, independently at each occurrence. -/
def Allowed (G : Gate (Completion Packet)) :=
  ∃ f ∈ pair, ∃ U : ℝ → Gate (Completion Packet), Generated f.gen U ∧ ∃ t : ℝ, G = U t

/-- Each allowed gate lies uniformly close to some translation on
the input domain. The comparison has no dependence on the duration. -/
theorem one_gate (G : Gate (Completion Packet)) (hG : Allowed G) :
    ∃ s : ℝ, ∀ v : Packet,
      ‖G (v : Completion Packet) - (translation s v : Completion Packet)‖ ≤
        4/100*‖v‖ := by
  obtain ⟨f,hf,U,hU,t,rfl⟩ := hG
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · refine ⟨t,fun v => ?_⟩
    rw [hU.agrees]
    change ‖(translation t v : Completion Packet) - (translation t v : Completion Packet)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  refine ⟨-t,fun v => ?_⟩
  rw [hU.agrees,← Completion.coe_sub,Completion.norm_coe]
  have h := twist_close angle_smooth (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)
    angle_small v t
  simpa only [show (4:ℝ)*(1/100) = 4/100 by ring] using! h

/-- Accumulated deviation from a single translation for any product
of allowed gates, irrespective of order or chosen real durations. -/
theorem list_close (w : List (Gate (Completion Packet))) (hw : ∀ G ∈ w, Allowed G) :
    ∃ s : ℝ, ∀ v : Packet,
      ‖product w (v : Completion Packet) - (translation s v : Completion Packet)‖ ≤
        w.length * (4/100:ℝ) * ‖v‖ := by
  induction w with
  | nil =>
    refine ⟨0,fun v => ?_⟩
    change ‖(v : Completion Packet) - (drift.act 0 v : Completion Packet)‖ ≤ _
    simp [drift.zero]
  | cons G gs ih =>
    obtain ⟨s,hs⟩ := one_gate G (hw G List.mem_cons_self)
    obtain ⟨t,ht⟩ := ih (fun A ha => hw A (List.mem_cons_of_mem _ ha))
    refine ⟨s+t,fun v => ?_⟩
    have he : translation (s+t) v = translation s (translation t v) := drift.add s t v
    rw [product,LinearIsometryEquiv.trans_apply,he,
      ← sub_add_sub_cancel _ (G (translation t v : Completion Packet))]
    refine (norm_add_le _ _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hi := hs (translation t v)
    rw [LinearIsometryEquiv.norm_map] at hi
    linarith only [hi,ht v]

/-- At time π/2 every list of at most four allowed factors misses
the specified input by at least 21/25 in the actual Hilbert norm. -/
theorem four_far (w : List (Gate (Completion Packet))) (hw : ∀ G ∈ w, Allowed G)
    (hn : w.length ≤ 4) {U : ℝ → Gate (Completion Packet)} (hU : Generated total.gen U) :
    21/25 ≤ ‖U (Real.pi/2) (input : Completion Packet) - product w (input : Completion Packet)‖ := by
  obtain ⟨s,hs⟩ := list_close w hw
  have hd := hs input
  rw [input_norm,mul_one] at hd
  have he : 1 ≤ ‖U (Real.pi/2) (input : Completion Packet) -
      (translation s input : Completion Packet)‖ := by
    rw [hU.agrees,← Completion.coe_sub,Completion.norm_coe]
    exact translation_far s
  have hl : (w.length : ℝ) ≤ 4 := by exact_mod_cast hn
  rw [← sub_add_sub_cancel _ (product w (input : Completion Packet))] at he
  exact le_trans (by norm_num : (21:ℝ)/25 ≤ 1-(4*(4/100)))
    (by linarith only [he.trans (norm_add_le _ _),hd,hl])

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
