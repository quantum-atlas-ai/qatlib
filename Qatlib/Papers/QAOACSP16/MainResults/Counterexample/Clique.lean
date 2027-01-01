/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Counterexample.Edges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The clique obstruction to Theorem 3

A complete graph satisfies Definition 4. Its cut fraction is
at most one half plus one over twice the degree, so no choice
of output algorithm can achieve a uniform gain of order D⁻¹ᐟ².
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Counterexample

open PredicateFour.CSPModel PredicateFour.Typicality
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A cut edge is the image of a pair with its first site on
one side and its second on the other. -/
theorem cut_ceiling (E : Finset (Sym2 V)) (z : V → Bool) :
    cut E z ≤ (Fintype.card V : ℝ)^2 / 4 := by
  let A := Finset.univ.filter fun v => z v = true
  let B := Finset.univ.filter fun v => ¬z v = true
  let C := E.filter fun e => parity z e = -1
  have hcut : cut E z = (C.card : ℝ) := by
    rw [cut,show (C.card : ℝ) = _ from (Finset.sum_boole (fun e => parity z e = -1) E).symm]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [cut_indicator,parity_mk]
      unfold Qatlib.Papers.QAOADepthCut22.MainResults.Definitions.sgn
      split <;> norm_num
  have hi : C ⊆ (A ×ˢ B).image (fun x => s(x.1,x.2)) := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    clear he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [parity_mk] at h
      cases hu : z u <;> cases hv : z v <;>
        norm_num [Qatlib.Papers.QAOADepthCut22.MainResults.Definitions.sgn,hu,hv] at h
      · exact Finset.mem_image.mpr ⟨(v,u),by simp [A,B,hu,hv],Sym2.eq_swap⟩
      · exact Finset.mem_image.mpr ⟨(u,v),by simp [A,B,hu,hv],rfl⟩
  have hc := (Finset.card_le_card hi).trans Finset.card_image_le
  rw [Finset.card_product] at hc
  have ha : A.card + B.card = Fintype.card V :=
    (Finset.card_filter_add_card_filter_not (fun v => z v = true)).trans Finset.card_univ
  rw [hcut,← ha,Nat.cast_add]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  nlinarith [sq_nonneg ((A.card : ℝ) - B.card)]

/-- The witness at occurrence bound D. -/
abbrev clique (D : ℕ) := completeGraph (Fin (D+1))

/-- Every site occurs in D constraints. -/
theorem clique_degree (D : ℕ) (v : Fin (D+1)) : (clique D).degree v = D := by
  change (completeGraph (Fin (D+1))).degree v = D
  rw [complete_graph_degree,Fintype.card_fin,Nat.add_sub_cancel]

/-- The number of clauses in the witness. -/
theorem clique_size (D : ℕ) : 2 * (clique D).edgeFinset.card = (D+1)*D := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [clique_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

variable {D : ℕ}

/-- For positive degree this gives a nonempty finite CSP. -/
theorem clique_nonempty (hD : 0 < D) : 0 < (clique D).edgeFinset.card := by
  have h := clique_size D
  have : 0 < (D+1)*D := Nat.mul_pos (Nat.succ_pos _) hD
  omega

/-- MaxCut on D+1 vertices as a CSP with full-scope XOR constraints. -/
def completeInstance (hD : 0 < D) := ofGraph (clique D) (clique_nonempty hD)

/-- All constraints are binary with a nonzero full-scope term.
The overlap and occurrence conditions use the source predicates. -/
theorem clique_hypotheses (hD : 0 < D) :
    NoOverlapping (completeInstance hD) ∧ BoundedDegree (completeInstance hD) D ∧
    mu (completeInstance hD) = 1/2 ∧
    ∀ i, ((completeInstance hD).con i).scope.card = 2 ∧
      ∀ z, ((completeInstance hD).con i).val z =
        (1 - charFun ((completeInstance hD).con i).scope z) / 2 := by
  refine ⟨no_overlap _ _,fun v => ?_,baseline _ _,fun i => ⟨width _ _ i,full _ _ i⟩⟩
  rw [completeInstance,occurrences,clique_degree]

/-- The absolute upper bound on the advantage applies to every
assignment, including every outcome of the quantum algorithm. -/
theorem clique_upper (hD : 0 < D) (z : Fin (D+1) → Bool) :
    satFraction (completeInstance hD) z ≤ mu (completeInstance hD) + 1/(2*D) := by
  have hm : 0 < ((completeInstance hD).m : ℝ) := Nat.cast_pos.mpr (completeInstance hD).hm
  have he : 2 * ((completeInstance hD).m : ℝ) = ((D:ℝ)+1) * D := by
    exact_mod_cast clique_size D
  have hc : satValue (completeInstance hD) z ≤ ((D:ℝ)+1)^2/4 := by
    rw [completeInstance,value]
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using cut_ceiling (clique D).edgeFinset z
  rw [satFraction,(div_le_iff₀ hm),(clique_hypotheses hD).2.2.1]
  refine hc.trans_eq ?_
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * ((D:ℝ)+1)) he]

/-- For any proposed positive coefficient and minimum degree,
one of these nontrivial instances violates the proposed guarantee. -/
theorem theorem_three_counterexample (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ (D : ℕ) (hD : 0 < D), N ≤ D ∧ NoOverlapping (completeInstance hD) ∧
      BoundedDegree (completeInstance hD) D ∧
      ∀ z, satFraction (completeInstance hD) z < mu (completeInstance hD) + c / Real.sqrt D := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/(2*c))^2)
  let D := n+N+1
  have hD : 0 < D := Nat.succ_pos _
  have ht : 1/(2*c) < Real.sqrt D :=
    Real.lt_sqrt_of_sq_lt (hn.trans_le (Nat.cast_le.mpr (by unfold D; omega)))
  obtain ⟨hh,hd,_⟩ := clique_hypotheses hD
  refine ⟨D,hD,by unfold D;omega,hh,hd,fun z => (clique_upper hD z).trans_lt ?_⟩
  exact add_lt_add_right (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h := (div_lt_iff₀ (by positivity)).mp ht
    have hp := mul_lt_mul_of_pos_left h (by positivity : 0 < Real.sqrt D)
    nlinarith only [hp,congrArg (fun t : ℝ => 2*c*t) (Real.sq_sqrt (Nat.cast_nonneg D))]) _

end Qatlib.Papers.QAOACSP16.MainResults.Counterexample
