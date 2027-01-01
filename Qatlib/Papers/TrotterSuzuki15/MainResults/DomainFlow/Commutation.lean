/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The entire commutator profile vanishes on the exact source trajectory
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



/-- Both real-time groups allowed in the proposed word. -/
def pair := [drift,back]

/-- The source summands have precisely the claimed total generator. -/
theorem pair_sum : total.gen = (pair.map Flow.gen).sum := by
  simpa [pair] using total_sum

/-- The reverse generator can be evaluated on every packet of
the small interval without any reference to its future trajectory. -/
theorem inside.back_gen {v : Packet} (h : inside v) :
    back.gen v = Complex.I • v - diff v := by
  change total.gen v - diff v = _
  rw [h.generator]

/-- This subspace is algebraically invariant under each of the two
generators. It need not be invariant under the separate unitaries. -/
theorem inside.generator_mem {v : Packet} (h : inside v) (g : Flow Packet) (hg : g ∈ pair) :
    inside (g.gen v) := by
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact h.diff_mem
  rw [h.back_gen]
  exact (tsupport_sub ((Complex.I • v : Packet) : ℝ → ℂ) (diff v)).trans
    (union_subset (h.scalar Complex.I) h.diff_mem)

/-- The two infinitesimal generators commute on the indicated
subspace of packets. -/
theorem inside.commute {v : Packet} (h : inside v) :
    drift.gen (back.gen v) = back.gen (drift.gen v) := by
  change diff (back.gen v) = back.gen (diff v)
  rw [h.back_gen,h.diff_mem.back_gen,map_sub,map_smul]

/-- Every bracket with two active letters vanishes on the subspace. -/
theorem inside.pair_zero {v : Packet} (h : inside v) (g f : Flow Packet)
    (hg : g ∈ pair) (hf : f ∈ pair) : ad g.gen f.gen v = 0 := by
  change g.gen (f.gen v) - f.gen (g.gen v) = 0
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hg hf
  rcases hg with rfl|rfl <;> rcases hf with rfl|rfl <;> simp only [h.commute,sub_self]

/-- Further bracketing with active letters preserves vanishing on
every packet within the plateau. -/
theorem nested_zero (w : List (Flow Packet)) (hw : ∀ g ∈ w, g ∈ pair)
    (Y : Operator Packet) (hy : ∀ v, inside v → Y v = 0) :
    ∀ v, inside v → nested Y w v = 0 := by
  induction w generalizing Y with
  | nil => exact hy
  | cons g xs ih =>
    apply ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) (ad g.gen Y)
    intro v hv
    change g.gen (Y v) - Y (g.gen v) = 0
    rw [hy v hv,hy _ (hv.generator_mem g (hw g List.mem_cons_self)),map_zero,sub_zero]

/-- Every positive bracket count gives zero on the whole exact
orbit, including all shifted starts of the local error formula. -/
theorem orbit_zero (s : ℝ) (g : Flow Packet) (hg : g ∈ pair) (w : List (Flow Packet))
    (hw : ∀ f ∈ w, f ∈ pair) (hn : 0 < w.length) :
    nested g.gen w (total.act s input) = 0 := by
  cases w with
  | nil => simp at hn
  | cons f xs =>
    rw [input_inside.orbit]
    exact nested_zero xs (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      (ad f.gen g.gen) (fun _ hv => hv.pair_zero f g (hw f List.mem_cons_self) hg)
      _ (input_inside.scalar _)

/-- The actual source maximum is zero at every order used in (4).
No convention for a divergent series is invoked. -/
theorem profile_zero (t : ℝ) {j : ℕ} (hj : 0 < j) : maximum pair total input t j = 0 := by
  have he : values pair total input t j ⊆ {0} := by
    intro z hz
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp hz
    obtain ⟨w,⟨hw,ha⟩,s,_,rfl⟩ := mem_iUnion₂.mp hg'
    change ‖nested g.gen w (total.act s input)‖ ∈ ({0} : Set ℝ)
    rw [orbit_zero s g hg w ha (hw.symm ▸ hj),norm_zero]
    exact Set.mem_singleton _
  rcases (values pair total input t j).eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [maximum,h]
  have hz' : z = 0 := he hz
  rw [hz'] at hz
  have hs := Set.Subset.antisymm he (Set.singleton_subset_iff.mpr hz)
  simp [maximum,hs]

end Gauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
