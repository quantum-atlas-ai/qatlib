/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Silent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A stationary component and a genuine relative phase on a single line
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



/-- All two-letter brackets also vanish on the remote subspace. -/
theorem silent.pair_zero {v : Packet} (h : silent v) (g f : Flow Packet)
    (hg : g ∈ pair) (hf : f ∈ pair) : ad g.gen f.gen v = 0 := by
  have he (w : Packet) (hw : silent w) : back.gen w = -diff w := by
    change total.gen w - diff w = _
    rw [hw.trivial.1,zero_sub]
  have hh : drift.gen (back.gen v) = back.gen (drift.gen v) := by
    change diff (back.gen v) = back.gen (diff v)
    rw [he v h,he _ h.diff_mem,map_neg]
  change g.gen (f.gen v) - f.gen (g.gen v) = 0
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg hf
  rcases hg with rfl|rfl <;> rcases hf with rfl|rfl <;> simp only [hh,sub_self]

/-- Bracketing any operator that annihilates the remote subspace
with another active generator preserves that property. -/
theorem remote_nested_zero (w : List (Flow Packet)) (hw : ∀ g ∈ w, g ∈ pair)
    (Y : Operator Packet) (hy : ∀ v, silent v → Y v = 0) :
    ∀ v, silent v → nested Y w v = 0 := by
  induction w generalizing Y with
  | nil => exact hy
  | cons g xs ih =>
    apply ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) (ad g.gen Y)
    intro v hv
    have hm := (hv.action g (hw g List.mem_cons_self)).choose_spec.2
    change g.gen (Y v) - Y (g.gen v) = 0
    rw [hy v hv,hy _ hm,map_zero,sub_zero]

/-- The unnormalized superposition has norm between one and two. -/
theorem sum_norm : 1 ≤ ‖input + remote‖ ∧ ‖input + remote‖ ≤ 2 := by
  constructor
  · refine input_norm.symm.trans_le (Packet.mono fun x => ?_)
    rw [add_eval]
    rcases disjoint x with h|h <;> simp [h]
  simpa only [input_norm,remote_norm,one_add_one_eq_two] using norm_add_le input remote

/-- A normalized real packet with a stationary remote component. -/
def mixed : Packet := ‖input + remote‖⁻¹ • (input + remote)

/-- The concrete two-lump packet has Hilbert norm one. -/
theorem mixed_norm : ‖mixed‖ = 1 := by
  have hp : 0 < ‖input + remote‖ := lt_of_lt_of_le zero_lt_one sum_norm.1
  rw [mixed,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']

/-- Every positive-order active commutator vanishes along the
entire two-component orbit, despite its nonconstant relative phase. -/
theorem mixed_zero (s : ℝ) (g : Flow Packet) (hg : g ∈ pair) (w : List (Flow Packet))
    (hw : ∀ f ∈ w, f ∈ pair) (hn : 0 < w.length) :
    nested g.gen w (total.act s mixed) = 0 := by
  have hr : nested g.gen w remote = 0 := by
    cases w with
    | nil => simp at hn
    | cons f xs =>
      exact remote_nested_zero xs (fun a ha => hw a (List.mem_cons_of_mem _ ha))
        (ad f.gen g.gen) (fun _ hv => hv.pair_zero f g (hw f List.mem_cons_self) hg)
        _ remote_silent
  rw [mixed,← Complex.coe_smul,map_smul,map_add,map_smul,map_add,
    orbit_zero s g hg w hw hn,remote_silent.trivial.2,hr,zero_add,smul_zero]

/-- The original maxima vanish at every bracket count used in (4)
for the superposition with a stationary phase reference. -/
theorem mixed_profile (t : ℝ) {j : ℕ} (hj : 0 < j) :
    maximum pair total mixed t j = 0 := by
  have he : values pair total mixed t j ⊆ {0} := by
    intro z hz
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp hz
    obtain ⟨w,⟨hw,ha⟩,s,_,rfl⟩ := mem_iUnion₂.mp hg'
    change ‖nested g.gen w (total.act s mixed)‖ ∈ ({0} : Set ℝ)
    rw [mixed_zero s g hg w ha (hw.symm ▸ hj),norm_zero]
    exact Set.mem_singleton _
  rcases (values pair total mixed t j).eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [maximum,h]
  have hz' : z = 0 := he hz
  rw [hz'] at hz
  have hs := Set.Subset.antisymm he (Set.singleton_subset_iff.mpr hz)
  simp [maximum,hs]

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
