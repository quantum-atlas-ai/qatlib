/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Tail
public import Qatlib.Papers.QAOACSP16.MainResults.Uniform.Every
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured schedules with a reciprocal input-size error

Keep the original phase padding, measurement count and selection rule.
Only the proof of the instance event changes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Estimate Trial Generalized
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {m k D : ℕ} {v s B : ℝ} (A : Drive V P m)

/-- At the normalized scale, independent shots and comparison of the
observed scores suffice with the original repetition rule. -/
theorem shots_bound (ha : A.bounded) (hc : A.centered) (hi : Function.Injective A.support)
    (hd : A.degree D) (hw : ∀ i, (A.support i).card ≤ k)
    (hm : 0 < m) (hD : 0 < D) (hv : 0 < v) (hmass : v*m ≤ mass A)
    (hl : Selection.slack k ≤ Selection.rate k v * Real.sqrt D) (hs : 0 < s) :
    1 - loss k v / m ≤ eventMass A.samples (fun x =>
      1 - 1/s ≤ (shots (A.cost x) (angle k) (phaseAngle D)).probEvent
        (fun y => gap k D v * m ≤ A.cost x (best (A.cost x) (rounds_pos k D v s) y))) := by
  refine (instances A ha hc hi hd hw hm hD hv hmass hl).trans (eventMass_mono _ _ _ ?_)
  intro x hx
  let L := shots (A.cost x) (angle k) (phaseAngle D)
  have hp := gap_pos k hD hv
  have hm' : 0 < (m:ℝ) := by positivity
  have e : gap k D v * m + gap k D v * m ≤ L.expect (A.cost x) := by
    refine le_trans (le_of_eq ?_) hx
    unfold gap
    ring
  exact (confidence hs hp (rounds_ge k D v s)).trans
    (selected L _ (mul_pos hp hm').le hm' (Generalized.cap A ha x) e _
      (best_ge _ (rounds_pos _ _ _ _)))

/-- Independent finite inputs with an arbitrary common positive cap B.
The conditional shot guarantee and the high-probability statement about
the input are separate. -/
theorem finite (hB : 0 < B) (ha : ∀ i q, |A.amplitude i q| ≤ B)
    (hc : A.centered) (hi : Function.Injective A.support)
    (hd : A.degree D) (hw : ∀ i, (A.support i).card ≤ k)
    (hm : 0 < m) (hD : 0 < D) (hv : 0 < v) (hmass : v*m ≤ mass A) (hs : 0 < s) :
    let u := v / (2*B)^2
    let d := Uniform.padded k D u
    1 - loss k u / m ≤ eventMass A.samples (fun x =>
      1 - 1/s ≤ (shots (A.cost x) (angle k) (phaseAngle d / (2*B))).probEvent
        (fun y => 2*B * (Uniform.coefficient k u / Real.sqrt D) * m ≤
          A.cost x (best (A.cost x) (rounds_pos k d u s) y))) := by
  intro u d
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨hp,hl⟩ := Uniform.large k D u hD hu
  have hnorm : u * m ≤ mass (normalize A B) := by
    rw [normalized_mass]
    unfold u
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmass (sq_nonneg _)
  have hd' : (normalize A B).degree d := fun j =>
    (hd j).trans (Uniform.ge k D u)
  have e := shots_bound (normalize A B) (normalized_bound A B hB ha)
    (normalized_center A B hc) hi hd' hw hm hp hu hnorm hl hs
  refine e.trans (eventMass_mono _ _ _ ?_)
  intro x hx
  rw [normalized_shots] at hx
  refine hx.trans (record_mono _ _ _ ?_)
  intro y hy
  let z := best ((normalize A B).cost x) (rounds_pos k d u s) y
  have hz : gap k d u * m ≤ A.cost x z / (2*B) := by
    rw [← normalized_cost]
    exact hy
  have hn : A.cost x z ≤ A.cost x (best (A.cost x) (rounds_pos k d u s) y) :=
    best_ge _ _ _ _
  rw [← Uniform.margin]
  refine le_trans (le_of_eq ?_) (((le_div_iff₀ (by positivity)).mp hz).trans hn)
  unfold d
  ring

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
