/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.ScalePhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A bounded real-weight version of Lemma 4

The finite guarantee displays the dependence on the amplitude
cap and the average variance floor. No uniform gain follows if
the floor may shrink with the instance size.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Generalized

open Readout Dependence Estimate Trial
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-- Monotonicity of the probability of an event on a sequence
of independent circuit measurements. -/
theorem record_mono {X : Type} [Fintype X] (L : FinDist X) {r : ℕ}
    (E F : (Fin r → X) → Prop) [DecidablePred E] [DecidablePred F] (he : ∀ y, E y → F y) :
    L.probEvent E ≤ L.probEvent F := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ =>
    Finset.prod_nonneg fun _ _ => L.nonneg _)
  exact fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he y (Finset.mem_filter.mp hy).2⟩

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {m k D : ℕ} {w B s : ℝ} {A : Drive V P m}

/-- Uniformly bounded, independent and centered real-weight
Max-XOR. The assignment is selected from repetitions of the
physical circuit using the original real-valued objective. -/
theorem weighted (hB : 0 < B) (hb : ∀ i p, |A.amplitude i p| ≤ B) (hc : A.centered)
    (hw : ∀ i, (A.support i).card ≤ k) (hd : A.degree (D+1)) (hm : 0 < m) (hk : 0 < k)
    (hD : 0 < D) (hw' : 0 < w) (hmass : w * m ≤ mass A)
    (hl : Selection.slack k ≤ Selection.rate k (w/(2*B)^2) * Real.sqrt D) (hs : 0 < s) :
    let v := w/(2*B)^2
    1 - (32*(k:ℝ)^2 / Selection.rate k v ^ 2)*((D:ℝ)^3/m) ≤
      eventMass A.samples (fun ω =>
        1 - 1/s ≤ (shots (A.cost ω) (angle k) (phaseAngle D / (2*B))).probEvent
          (fun y => 2*B * gap k D v * m ≤ A.cost ω (best (A.cost ω) (rounds_pos k D v s) y))) := by
  intro v
  have hv : 0 < v := by unfold v;positivity
  have hmass' : v * m ≤ mass (normalize A B) := by
    rw [normalized_mass]
    unfold v
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmass (sq_nonneg _)
  have ha := typical (normalized_bound A B hB hb) (normalized_center A B hc) hw hd
    hm hk hD hv hmass' hl hs
  refine ha.trans (eventMass_mono _ _ _ ?_)
  intro ω hω
  rw [normalized_shots] at hω
  refine hω.trans (record_mono _ _ _ ?_)
  intro y hy
  let z := best ((normalize A B).cost ω) (rounds_pos k D v s) y
  have hz : gap k D v * m ≤ A.cost ω z / (2*B) := by
    rw [← normalized_cost]
    exact hy
  have hu : A.cost ω z ≤ A.cost ω (best (A.cost ω) (rounds_pos k D v s) y) :=
    best_ge _ _ _ _
  refine le_trans (le_of_eq ?_) (((le_div_iff₀ (by positivity)).mp hz).trans hu)
  ring

end Qatlib.Papers.QAOACSP16.MainResults.Generalized
