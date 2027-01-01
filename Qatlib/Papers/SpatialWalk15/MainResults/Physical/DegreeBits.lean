/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The degree difference as a sum of independent edge variables

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Real-valued degree of a vertex, independent of the representation
of decidable adjacency. -/
def valence (G : SimpleGraph V) (i : V) := ((G.incidenceSet i).ncard:ℝ)

omit [DecidableEq V] in
/-- Agreement with the graph-theoretic degree. -/
theorem valence_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    valence G i = (G.degree i:ℝ) := by rw [valence,G.ncard_incidenceSet]

/-- An edge coefficient in the degree count. -/
def incident (i : V) (e : EdgeIndex V) : ℝ := if i ∈ e.val then 1 else 0

/-- The active incident bits and the edges incident in the graph are
in one-to-one correspondence. -/
def incidentCode (G : SimpleGraph V) (i : V) :
    {e : EdgeIndex V // bits G e = true ∧ i ∈ e.val} ≃ G.incidenceSet i where
  toFun e := ⟨e.val.val,of_decide_eq_true e.property.1,e.property.2⟩
  invFun e := ⟨⟨e.val,G.edgeSet_subset_compl_diagSet e.property.1⟩,
    decide_eq_true e.property.1,e.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Degree as a sum of independent bits, retaining the shared edge
when two vertices are later compared. -/
theorem degree_bits (G : SimpleGraph V) (i : V) :
    valence G i = ∑ e, if bits G e then incident i e else 0 := by
  have he : ∀ e : EdgeIndex V, (if bits G e then incident i e else 0) =
      if bits G e = true ∧ i ∈ e.val then (1:ℝ) else 0 := by
    intro e
    simp [incident,ite_and]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype,
    valence,← Nat.card_coe_set_eq,← Nat.card_congr (incidentCode G i),Nat.card_eq_fintype_card]

/-- The characteristic function of two degrees. -/
theorem degree_character (p : unitInterval) (i j : V) (x : ℝ) :
    cmean p (fun G => unitExp (x*(valence G i-valence G j))) =
      ∏ e, coinPhase p (x*(incident i e-incident j e)) := by
  have he : ∀ G : SimpleGraph V, x*(valence G i-valence G j) =
      ∑ e, if bits G e then x*(incident i e-incident j e) else 0 := by
    intro G
    rw [degree_bits,degree_bits,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split <;> ring
  simp_rw [he]
  exact characteristic p _

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
