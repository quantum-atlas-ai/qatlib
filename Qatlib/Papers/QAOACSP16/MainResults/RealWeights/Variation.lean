/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.InputTail
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Perturbations of independent finite draws

Replacing one marginal changes the sum of absolute differences
by exactly its own error. The product estimate obtained by changing
one coordinate at a time has no factor exponential in the number
of possible strings.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Variation

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {X : Type} [Fintype X] {m : ℕ}

/-- The ℓ¹ error between two probability arrays. -/
def distance (L K : FinDist X) := ∑ x, |L.prob x - K.prob x|

/-- Triangle inequality for changes to a sampling procedure. -/
theorem triangle (L K M : FinDist X) :
    distance L M ≤ distance L K + distance K M := by
  rw [distance,distance,distance,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _

variable [DecidableEq X] (p q : Fin m → FinDist X)

/-- One changed coordinate in a product law. -/
theorem single (i : Fin m) (h : ∀ j, j ≠ i → p j = q j) :
    distance (independentSampleLaw p) (independentSampleLaw q) = distance (p i) (q i) := by
  let f (j : Fin m) (x : X) :=
    if j = i then |(p i).prob x - (q i).prob x| else (p j).prob x
  have he (z : Fin m → X) :
      |(independentSampleLaw p).prob z - (independentSampleLaw q).prob z| =
        ∏ j, f j (z j) := by
    let S := Finset.univ.erase i
    have hp : (∏ j ∈ S, (q j).prob (z j)) = ∏ j ∈ S, (p j).prob (z j) :=
      Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
    have hf : (∏ j ∈ S, f j (z j)) = ∏ j ∈ S, (p j).prob (z j) :=
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
    simp only [independentSampleLaw]
    rw [← Finset.mul_prod_erase _ (fun j => (p j).prob (z j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (q j).prob (z j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => f j (z j)) (Finset.mem_univ i)]
    rw [hp,hf,← sub_mul,abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun j _ => (p j).nonneg (z j))]
    simp only [f,ite_true,S]
  rw [distance,Finset.sum_congr rfl (fun z _ => he z),← Fintype.prod_sum f,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [f,ite_true,distance]
  · intro j _ hj
    simp only [f,ite_eq_right hj,FinDist.sum_one]

/-- Stability of entire independent records. -/
theorem joint :
    distance (independentSampleLaw p) (independentSampleLaw q) ≤
      ∑ i, distance (p i) (q i) := by
  let r (S : Finset (Fin m)) (j : Fin m) := if j ∈ S then p j else q j
  have hs (S : Finset (Fin m)) :
      distance (independentSampleLaw (r S)) (independentSampleLaw q) ≤
        ∑ i ∈ S, distance (p i) (q i) := by
    induction S using Finset.induction_on with
    | empty => simp [r,distance]
    | @insert i S hi ih =>
      have hx (j) (hj : j ≠ i) : r (insert i S) j = r S j := by simp [r,hj]
      refine (triangle _ (independentSampleLaw (r S)) _).trans ?_
      rw [single _ _ i hx,Finset.sum_insert hi]
      simpa only [r,Finset.mem_insert_self,ite_true,ite_eq_right hi] using
        add_le_add_right ih (distance (p i) (q i))
  simpa only [r,Finset.mem_univ,ite_true] using hs Finset.univ

omit [DecidableEq X] in
/-- Keep the guarantee only on points with positive ideal mass.
This permits deterministic readout error estimates on that support. -/
theorem retain (L K : FinDist X) (E : X → Prop) [DecidablePred E] :
    eventMass L E - distance L K ≤ eventMass K (fun x => E x ∧ 0 < L.prob x) := by
  rw [eventMass,distance,eventMass,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : E x ∧ 0 < L.prob x
  · rw [ite_eq_left h,ite_eq_left h.1]
    linarith [le_abs_self (L.prob x-K.prob x)]
  rw [ite_eq_right h]
  split
  · next he =>
    have hz : L.prob x ≤ 0 := le_of_not_gt fun hx => h ⟨he,hx⟩
    exact sub_nonpos.mpr (hz.trans (abs_nonneg _))
  · exact sub_nonpos.mpr (abs_nonneg _)

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Variation
