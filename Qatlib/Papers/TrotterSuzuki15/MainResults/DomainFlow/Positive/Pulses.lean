/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A duration-independent exclusion for all products of at most four pulses
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- The length unit in (3) with completely unrestricted real
durations for the two new physical summands. -/
def admissible (G : Gate (Completion Packet)) :=
  ∃ f ∈ terms, ∃ U : ℝ → Gate (Completion Packet), Generated f.gen U ∧ ∃ t : ℝ, G = U t

/-- Uniform closeness of one physical gate to a translation,
on every unit vector of the smooth domain. -/
def near (G : Gate (Completion Packet)) (ε : ℝ) :=
  ∃ s : ℝ, ∀ v : Packet, ‖G (v : Completion Packet) - (translation s v : Completion Packet)‖ ≤
    ε*‖v‖

/-- Composition adds the two uniform deviations and the translation
times. Arbitrary signs and sizes of these times are allowed. -/
theorem near.comp {G F : Gate (Completion Packet)} {a b : ℝ} (hg : near G a)
    (hf : near F b) : near (F.trans G) (a+b) := by
  obtain ⟨s,hs⟩ := hg
  obtain ⟨t,ht⟩ := hf
  refine ⟨s+t,fun v => ?_⟩
  have he : translation (s+t) v = translation s (translation t v) := drift.add s t v
  rw [LinearIsometryEquiv.trans_apply,he,
    ← sub_add_sub_cancel _ (G (translation t v : Completion Packet))]
  refine (norm_add_le _ _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map,add_comm a,add_mul]
  exact add_le_add (ht v) (by simpa only [LinearIsometryEquiv.norm_map] using hs (translation t v))

/-- The estimate extends to every finite list satisfying the
individual uniform bound. -/
theorem near.prod (w : List (Gate (Completion Packet))) {ε : ℝ}
    (hw : ∀ G ∈ w, near G ε) : near (product w) (w.length * ε) := by
  induction w with
  | nil =>
    refine ⟨0,fun v => ?_⟩
    change ‖(v : Completion Packet) - (drift.act 0 v : Completion Packet)‖ ≤ _
    simp [drift.zero]
  | cons G w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (hw G List.mem_cons_self).comp (ih fun F hf => hw F (List.mem_cons_of_mem _ hf))

/-- Each permitted physical pulse lies within 44/1000 of a
translation, including pulses of arbitrarily long duration. -/
theorem admissible.near {G : Gate (Completion Packet)} (hG : admissible G) :
    near G (44/1000) := by
  obtain ⟨f,hf,U,hU,t,rfl⟩ := hG
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · refine ⟨t,fun v => ?_⟩
    rw [hU.agrees]
    change ‖(translation t v : Completion Packet) - (translation t v : Completion Packet)‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  refine ⟨-t,fun v => ?_⟩
  rw [hU.agrees,← Completion.coe_sub,Completion.norm_coe]
  have h := twist_close smooth (by norm_num : (0:ℝ) ≤ 11/1000) (by norm_num) small v t
  simpa only [show (4:ℝ)*(11/1000) = 44/1000 by ring] using! h

/-- The perturbed target stays at least 73/1000 away from every
four-pulse realization even with arbitrary global phase. -/
theorem separated (w : List (Gate (Completion Packet))) (hw : ∀ G ∈ w, admissible G)
    (hn : w.length ≤ 4) {U : ℝ → Gate (Completion Packet)} (hU : Generated (waves 0).gen U)
    (c : ℂ) (hc : ‖c‖ = 1) :
    73/1000 ≤ ‖c • U (Real.pi/2) (mixed : Completion Packet) - product w (mixed : Completion Packet)‖ := by
  obtain ⟨s,hs⟩ := near.prod w (fun G hG => (hw G hG).near)
  have hd := hs mixed
  rw [mixed_norm,mul_one] at hd
  have he : 249/1000 ≤ ‖c • U (Real.pi/2) (mixed : Completion Packet) -
      (translation s mixed : Completion Packet)‖ := by
    rw [hU.agrees,← Completion.coe_smul,← Completion.coe_sub,Completion.norm_coe]
    exact target_far c hc s
  have hl : (w.length : ℝ) ≤ 4 := by exact_mod_cast hn
  rw [← sub_add_sub_cancel _ (product w (mixed : Completion Packet))] at he
  linarith only [he.trans (norm_add_le _ _),hd,hl]

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
