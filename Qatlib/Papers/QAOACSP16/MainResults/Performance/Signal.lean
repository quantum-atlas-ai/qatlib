/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The expected excess of the full measured objective

The estimate counts every nonconstant monomial of each predicate.
It also applies when two or more different predicates select the
same term for evolution. The resulting lower bound depends on the
total selected second moment, so degenerate clauses can be included.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open PredicateFour.CSPModel PredicateFour.CSPFamily Readout Estimate

/-- Maximum accumulated per-constraint quadratic error coefficient. -/
def slack (k : ℕ) := (2:ℝ)^k * Estimate.error k

/-- The accumulated error constant is positive. -/
theorem slack_pos (k : ℕ) : 0 < slack k := mul_pos (by positivity) (error_pos k)

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} (T : Selection F) {k D : ℕ}
variable (ht : F.Typical) (hb : F.BooleanValues) (hw : F.BoundedArity k)
variable (hd : F.BoundedDegree (D+1)) (hD : 0 < D)
include ht hb hw hd hD

/-- A different monomial of the marked predicate contributes
at most the explicit O(1/D) remainder of Section 4.2. -/
theorem remainder (i : Fin F.m) {S : Finset V} (hs : S.Nonempty)
    (hi : S ⊆ F.scope i) (hne : S ≠ T.pick i) (β : ℝ) :
    |T.drive.contribution i (factor F i S) (phaseAngle D) S β| ≤ Estimate.error k / D := by
  have h (p : P) : |factor F i S p| ≤ 1 := (Walsh.bounded (hb i p) hs).trans (by norm_num)
  exact other_at_degree (T.bounded hb) (T.centered ht) (T.degree hd) hD h
    (factor_centered ht i hs) ((Finset.card_le_card hi).trans (hw i)) hne β

/-- The exact signed contribution at the selected support has a
positive linear part whenever its second moment is positive. -/
theorem selected_term (i : Fin F.m) :
    gain k * T.drive.second i / Real.sqrt D - Estimate.error k / D ≤
      T.drive.contribution i (factor F i (T.pick i)) (phaseAngle D) (T.pick i) (angle k) :=
  selected_at_degree (T.bounded hb) (T.centered ht) (T.degree hd) hD
    ((Finset.card_le_card (T.inside i)).trans (hw i))

/-- A finite lower bound per sampled clause, summed over its
full Fourier support. -/
theorem clause_floor (i : Fin F.m) :
    gain k * T.drive.second i / Real.sqrt D - slack k / D ≤
      F.instanceLaw.expect (T.increment (angle k) (phaseAngle D) i) := by
  let L := (F.scope i).powerset.erase ∅
  let g := gain k * T.drive.second i / Real.sqrt D
  let r := Estimate.error k / D
  have hlt : T.pick i ∈ L :=
    Finset.mem_erase.mpr ⟨(T.active i).ne_empty,Finset.mem_powerset.mpr (T.inside i)⟩
  have hs : (L.card : ℝ) ≤ (2:ℝ)^k := by
    have hc : L.card ≤ 2^k := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hw i)
    exact_mod_cast hc
  have hr : 0 ≤ r := div_nonneg (error_pos k).le (Nat.cast_nonneg _)
  rw [contribution_sum]
  calc
    _ ≤ g - L.card*r := by
      rw [slack,mul_div_assoc ((2:ℝ)^k) (Estimate.error k)]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hs hr) _
    _ = ∑ S ∈ L, ((if S = T.pick i then g else 0) - r) := by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left hlt,
        Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun S hS => ?_
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hS
      split
      · rename_i h
        subst S
        exact T.selected_term ht hb hw hd hD i
      · rename_i h
        rw [zero_sub]
        exact (abs_le.mp (T.remainder ht hb hw hd hD i
          (Finset.nonempty_iff_ne_empty.mpr hn) (Finset.mem_powerset.mp hm) h _)).1

/-- Finite form of the mean improvement, including the full cost
of the unselected harmonics for all m clauses. -/
theorem total_floor :
    gain k * T.mass / Real.sqrt D - F.m * (slack k / D) ≤
      F.instanceLaw.expect (T.advantage (angle k) (phaseAngle D)) := by
  have he : F.instanceLaw.expect (T.advantage (angle k) (phaseAngle D)) =
      ∑ i, F.instanceLaw.expect (T.increment (angle k) (phaseAngle D) i) := by
    unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
    simp only [advantage_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => T.clause_floor ht hb hw hd hD i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div,← Finset.mul_sum]
  rfl

end Qatlib.Papers.QAOACSP16.MainResults.Selection
