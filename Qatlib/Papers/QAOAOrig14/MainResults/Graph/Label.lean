/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Shape
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One finite type for each measured edge, chosen before the angles

Select a numbering of the small support graph. The label records an
isomorphism class. Its value is the measured mean for every choice
of QAOA angles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (enumerate)

variable [Fintype V] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ x, G.degree x ≤ D+1)

omit [G.LocallyFinite] in
/-- The physical edge mean can also be computed from its zero-one
indicator in the output distribution. -/
theorem edge_expect (β γ : Fin p → ℝ) (e : Sym2 V) :
    (distribution β γ G).expect (score e) = edgeScore G β γ e := by
  unfold distribution Sampling.law Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
  simp only [instance_cost,score,← mul_div_assoc,mul_sub,mul_one,← Finset.sum_div,
    Finset.sum_sub_distrib,probability_total,edgeScore]

/-- Witness that a finite type really encodes the marked edge and
its clipped cost graph. -/
def represents (G : SimpleGraph V) [G.LocallyFinite] (p : ℕ)
    (e : Sym2 V) {q : ℕ} (g : Shape q) : Prop :=
  ∃ u v : V, e = s(u,v) ∧ ∃ a : Fin g.1.val ≃ (↥(sitesAt G p u v)),
    g.2.1 = region a (treeEdges G p u v) ∧ Sym2.map (site a) g.2.2 = e

include hd in
/-- For every edge there is a marked graph of bounded size giving the
same readout simultaneously for all angles. Its edges are themselves
drawn from the original cone. -/
theorem finite_representative (p : ℕ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ g : Shape (2 * widthSum D p), represents G p e g ∧ ∀ β γ : Fin p → ℝ,
      edgeScore G β γ e = evalShape β γ g := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : G.Adj a b := by simpa using he
    let S := sitesAt G p a b
    let k : Fin (2 * widthSum D p + 1) := ⟨S.card,Nat.lt_succ_of_le (radius_bound hd h p)⟩
    let z : Fin k.val ≃ (↥S) := enumerate rfl
    have ha : a ∈ S := Finset.mem_union_left _ (root_mem G p b a)
    have hb : b ∈ S := Finset.mem_union_right _ (root_mem G p a b)
    let m := s(z.symm ⟨a,ha⟩,z.symm ⟨b,hb⟩)
    have hm : Sym2.map (site z) m = s(a,b) := by simp [m,site]
    refine ⟨⟨k,region z (treeEdges G p a b),m⟩,⟨a,b,rfl,z,rfl,hm⟩,?_⟩
    intro β γ
    rw [← edge_expect]
    exact congrArg Complex.re (assigned z β γ h rfl m hm)

/-- The isomorphism type assigned to an original edge. The definition
does not take angle arguments. -/
def label (p : ℕ) (e : ↥G.edgeFinset) : Kind (2 * widthSum D p) :=
  Quotient.mk _ (finite_representative hd p e.property).choose

/-- The type of each input edge comes from its physical cone. -/
theorem label_witness (p : ℕ) (e : ↥G.edgeFinset) :
    ∃ g, represents G p e.val g ∧ Quotient.mk (shapeSetoid _) g = label hd p e :=
  ⟨_,(finite_representative hd p e.property).choose_spec.1,rfl⟩

/-- The same type gives the same readout function independently of
the number of qubits in the original problem. -/
theorem label_score (β γ : Fin p → ℝ) (e : ↥G.edgeFinset) :
    edgeScore G β γ e.val = evalKind β γ (label hd p e) :=
  (finite_representative hd p e.property).choose_spec.2 β γ

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
