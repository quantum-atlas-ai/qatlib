/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Discrete.Access.GraphQuery.TriangleModels.TriangleOracles
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Nonadaptive triangle certificate flows

The certificate structure consists of the upward closures of three-edge triangle sets.
An arc loads one previously unread edge. One allocation of arc weights serves all triangles,
while the unit flow may depend on the certificate. This is the certificate-indexed model of
[BelovsRosmanis2012], Equation (1) ([arXiv:1210.3279v2](https://arxiv.org/abs/1210.3279v2)).
The positive cost is the worst certificate energy and the negative cost is the total arc weight.
This is the nonnegative-flow restriction of the real signed-flow program. Omitting an arc
from the support represents zero weight and zero flow. Compilation into quantum queries
is a separate result.
-/

open scoped BigOperators NNReal

namespace Qatlib.Foundations.GraphQuery.TriangleModels

/-- Two oracle inputs agree at every loaded coordinate. -/
def AgreeOn {I A : Type*} (x y : I → A) (loaded : Finset I) : Prop :=
  ∀ e ∈ loaded, x e = y e

/-- A predicate is determined by the triangle certificate when agreeing on its three
coordinates preserves the predicate. -/
def UsesTriangleCertificate {n : ℕ} {A : Type*}
    (valid : (Edge n → A) → Triangle n → Prop) : Prop :=
  ∀ x y t, AgreeOn x y t.edges → valid x t → valid y t

/-- The unweighted triangle predicate uses only the certified Boolean coordinates. -/
theorem adjacency_uses_triangle_certificate {n : ℕ} :
    UsesTriangleCertificate (AdjacencyTriangle (n := n)) := by
  intro x y t h hx
  simpa [AdjacencyTriangle, h t.ab (by simp [Triangle.edges]),
    h t.bc (by simp [Triangle.edges]), h t.ac (by simp [Triangle.edges])] using hx

/-- Exact integer triangle finding uses the same three addresses, with the target fixed. -/
theorem exact_uses_triangle_certificate {n : ℕ} (target : ℤ) :
    UsesTriangleCertificate (fun x : Edge n → Option ℤ => ExactTriangle x target) := by
  intro x y t h hx
  simpa [ExactTriangle, h t.ab (by simp [Triangle.edges]),
    h t.bc (by simp [Triangle.edges]), h t.ac (by simp [Triangle.edges])] using hx

/-- The modular triangle-sum predicate uses the same certificate as Boolean adjacency. -/
theorem modular_uses_triangle_certificate {n q : ℕ} :
    UsesTriangleCertificate (ModularTriangle (n := n) (q := q)) := by
  intro x y t h hx
  simpa [ModularTriangle, h t.ab (by simp [Triangle.edges]),
    h t.bc (by simp [Triangle.edges]), h t.ac (by simp [Triangle.edges])] using hx

/-- Once all three addresses have been loaded, a verified witness remains valid under any
completion of the same answers. -/
theorem certificate_sound {n : ℕ} {A : Type*} {valid : (Edge n → A) → Triangle n → Prop}
    (hvalid : UsesTriangleCertificate valid) {x y : Edge n → A} {t : Triangle n}
    {loaded : Finset (Edge n)} (hloaded : t.edges ⊆ loaded) (h : AgreeOn x y loaded)
    (hx : valid x t) : valid y t :=
  hvalid x y t (fun e he => h e (hloaded he)) hx

/-- A unit learning-graph arc consists of the loaded set and a fresh coordinate. -/
abbrev LoadArc (I : Type*) := {p : Finset I × I // p.2 ∉ p.1}

/-- The loaded set before the query. -/
def LoadArc.source {I : Type*} (a : LoadArc I) : Finset I := a.1.1

/-- The loaded set after the query. -/
def LoadArc.target {I : Type*} [DecidableEq I] (a : LoadArc I) : Finset I := insert a.1.2 a.source

/-- Each arc loads exactly one new coordinate. -/
theorem LoadArc.target_card {I : Type*} [DecidableEq I] (a : LoadArc I) :
    a.target.card = a.source.card + 1 := Finset.card_insert_of_notMem a.2

/-- A finite nonadaptive learning graph with positive weights on its supported arcs and a
nonnegative unit flow for each triangle. Conservation is imposed at each non-root set
missing at least one certificate edge. Only weights and flows on the declared support
enter the constraints and costs. -/
structure CertificateFlow (n : ℕ) where
  arcs : Finset (LoadArc (Edge n))
  weight : LoadArc (Edge n) → ℝ≥0
  weight_pos : ∀ a ∈ arcs, 0 < weight a
  flow : Triangle n → LoadArc (Edge n) → ℝ≥0
  root : ∀ t, ∑ a ∈ arcs with a.source = ∅, flow t a = 1
  balance : ∀ (t : Triangle n) (s : Finset (Edge n)), s ≠ ∅ → ¬ t.edges ⊆ s →
    (∑ a ∈ arcs with a.target = s, flow t a) = ∑ a ∈ arcs with a.source = s, flow t a

/-- The negative cost is the sum of the weights of all supported unit arcs. -/
def CertificateFlow.negativeCost {n : ℕ} (g : CertificateFlow n) : ℝ≥0 :=
  ∑ a ∈ g.arcs, g.weight a

/-- The positive energy for one certificate is the squared flow divided by arc weight,
summed over the support. -/
noncomputable def CertificateFlow.energy {n : ℕ} (g : CertificateFlow n) (t : Triangle n) : ℝ≥0 :=
  ∑ a ∈ g.arcs, g.flow t a ^ 2 / g.weight a

/-- The worst positive energy over all triangle certificates, or zero when there are none. -/
noncomputable def CertificateFlow.positiveCost {n : ℕ} (g : CertificateFlow n) : ℝ≥0 :=
  Finset.univ.sup g.energy

/-- The learning-graph cost is the geometric mean of the negative and positive costs. -/
noncomputable def CertificateFlow.cost {n : ℕ} (g : CertificateFlow n) : ℝ :=
  Real.sqrt (g.negativeCost * g.positiveCost : ℝ≥0)

/-- A bound on the energy of every certificate bounds the worst-case positive cost. -/
theorem CertificateFlow.positive_cost_le_iff {n : ℕ} (g : CertificateFlow n) (b : ℝ≥0) :
    g.positiveCost ≤ b ↔ ∀ t, g.energy t ≤ b := by
  simp [positiveCost, Finset.sup_le_iff]

/-- A positive instance of either alphabet can use the same certificate-indexed flow.
The statement records its conservation law at every non-root, non-certifying set and
its energy bound in the common weight allocation. -/
theorem CertificateFlow.flow_for_positive_input {n : ℕ} {A : Type*} (g : CertificateFlow n)
    {valid : (Edge n → A) → Triangle n → Prop} (hvalid : UsesTriangleCertificate valid)
    {x : Edge n → A} (hx : ∃ t, valid x t) :
    ∃ t, valid x t ∧ g.energy t ≤ g.positiveCost ∧
      (∑ a ∈ g.arcs with a.source = ∅, g.flow t a) = 1 ∧
      (∀ s : Finset (Edge n), s ≠ ∅ → ¬ t.edges ⊆ s →
        (∑ a ∈ g.arcs with a.target = s, g.flow t a) = ∑ a ∈ g.arcs with a.source = s, g.flow t a) ∧
      ∀ (s : Finset (Edge n)) (y : Edge n → A), t.edges ⊆ s → AgreeOn x y s → valid y t := by
  obtain ⟨t, ht⟩ := hx
  exact ⟨t, ht, (g.positive_cost_le_iff _).mp le_rfl t, g.root t, g.balance t,
    fun _ _ hs hy => certificate_sound hvalid hs hy ht⟩

end Qatlib.Foundations.GraphQuery.TriangleModels
