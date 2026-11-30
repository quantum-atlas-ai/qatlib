/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Certificate flows on learning graphs

A vertex records the queried coordinates. Each arc loads one fresh coordinate and has a
positive weight independent of the input. The input type represents the promise domain.
Positive inputs supply a unit flow with absorption supported on certificate vertices.

This is the nonadaptive model of [Belovs2012], Definitions 3–4 and Equations (2)–(3).
See [the preprint](https://arxiv.org/abs/1205.1534v2).
-/

set_option autoImplicit false

namespace Qatlib.Concepts.LearningGraphs.FlowComplexity

/-- Finite learning graph data, allowing vertices with identical sets of loaded coordinates. -/
structure LearningGraph (K V E : Type*) [DecidableEq K] where
  root : V
  loaded : V → Finset K
  tail : E → V
  head : E → V
  query : E → K
  root_empty : loaded root = ∅
  fresh : ∀ e, query e ∉ loaded (tail e)
  head_loaded : ∀ e, loaded (head e) = insert (query e) (loaded (tail e))
  weight : E → ℝ
  weight_pos : ∀ e, 0 < weight e

/-- Two promised inputs agree on every coordinate in the given set. -/
def AgreesOn {X K A : Type*} (input : X → K → A) (S : Finset K) (x y : X) : Prop :=
  ∀ i ∈ S, input x i = input y i

/-- Agreement on the given set forces acceptance among inputs in the promise domain. -/
def IsPositiveCertificate {X K A : Type*} (input : X → K → A) (f : X → Bool)
    (x : X) (S : Finset K) : Prop :=
  ∀ y, AgreesOn input S x y → f y = true

variable {K V E X A : Type*} [DecidableEq K]

/-- Total mass of arcs whose selected endpoint lies in the given vertex set. -/
noncomputable def endpointFlux [Fintype E] (endpoint : E → V) (p : E → ℝ)
    (inside : V → Prop) : ℝ :=
  open Classical in ∑ e, if inside (endpoint e) then p e else 0

/-- A nonnegative unit flow whose absorbed mass is supported on positive certificates.
The balance at each vertex is outgoing mass minus incoming mass. -/
structure CertificateFlow [Fintype E] (G : LearningGraph K V E) (input : X → K → A)
    (f : X → Bool) (x : X) where
  mass : E → ℝ
  absorbed : V → ℝ
  mass_nonneg : ∀ e, 0 ≤ mass e
  absorbed_nonneg : ∀ v, 0 ≤ absorbed v
  absorbed_certificate : ∀ v, absorbed v ≠ 0 → IsPositiveCertificate input f x (G.loaded v)
  balance : ∀ v, endpointFlux G.tail mass (· = v) - endpointFlux G.head mass (· = v) =
    (open Classical in if v = G.root then 1 else 0) - absorbed v

/-- Summing vertex fluxes over a set counts each eligible endpoint once. -/
private theorem sum_endpoint_flux [Fintype E] [Fintype V]
    (endpoint : E → V) (p : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, endpointFlux endpoint p (· = v) = endpointFlux endpoint p (· ∈ S) := by
  classical
  unfold endpointFlux
  rw [Finset.sum_comm]
  congr 1
  ext e
  simp

/-- The disagreeing queries with an agreeing tail carry exactly one unit of positive flow. -/
theorem CertificateFlow.sum_first_disagreement [Fintype E] [Fintype V]
    {G : LearningGraph K V E} {input : X → K → A} {f : X → Bool} {x : X}
    (p : CertificateFlow G input f x) (y : X) (hy : f y = false) :
    (open Classical in ∑ e,
        if AgreesOn input (G.loaded (G.tail e)) x y ∧ input x (G.query e) ≠ input y (G.query e)
        then p.mass e else 0) = 1 := by
  classical
  let good := fun v => AgreesOn input (G.loaded v) x y
  let S := Finset.univ.filter good
  have hS (v : V) : v ∈ S ↔ good v := by simp [S]
  have hroot : G.root ∈ S := (hS _).2 (by simp [good, G.root_empty, AgreesOn])
  have habs (v : V) (hv : v ∈ S) : p.absorbed v = 0 := by
    by_contra h
    have := p.absorbed_certificate v h y ((hS _).1 hv)
    simp [hy] at this
  have hbalance := Finset.sum_congr (s₁ := S) rfl (fun v _ => p.balance v)
  simp only [Finset.sum_sub_distrib, sum_endpoint_flux] at hbalance
  have hzero : ∑ v ∈ S, p.absorbed v = 0 := Finset.sum_eq_zero habs
  rw [hzero, sub_zero, Finset.sum_ite_eq' S G.root, ite_eq_left hroot] at hbalance
  rw [← hbalance]
  unfold endpointFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hhead : G.head e ∈ S ↔
      input x (G.query e) = input y (G.query e) ∧ good (G.tail e) := by
    simp [hS, good, AgreesOn, G.head_loaded]
  simp only [hS (G.tail e), hhead, good]
  by_cases ht : AgreesOn input (G.loaded (G.tail e)) x y <;>
    by_cases hq : input x (G.query e) = input y (G.query e) <;> simp_all

/-- Negative cost for a negative input, given by the total arc weight. -/
noncomputable def LearningGraph.negativeCost [Fintype E] (G : LearningGraph K V E) : ℝ :=
  ∑ e, G.weight e

/-- Positive cost for a fixed positive input, given by its weighted squared flow energy. -/
noncomputable def LearningGraph.positiveCost [Fintype E] (G : LearningGraph K V E)
    (p : E → ℝ) : ℝ :=
  ∑ e, p e ^ 2 / G.weight e

/-- Flow energy is the squared Euclidean norm of the inverse-square-root weighted flow. -/
theorem LearningGraph.positive_cost_eq_norm_sq [Fintype E] (G : LearningGraph K V E)
    (p : E → ℝ) :
    G.positiveCost p = ‖(WithLp.toLp 2 fun e => p e / Real.sqrt (G.weight e) :
      EuclideanSpace ℝ E)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro e _
  change p e ^ 2 / G.weight e = (p e / Real.sqrt (G.weight e)) ^ 2
  rw [div_pow, Real.sq_sqrt (G.weight_pos e).le]

/-- Worst positive-input energy on a nonempty finite positive domain. -/
noncomputable def LearningGraph.worstPositiveCost [Fintype E] {P : Type*}
    [Fintype P] [Nonempty P] (G : LearningGraph K V E) (p : P → E → ℝ) : ℝ :=
  ⨆ x, G.positiveCost (p x)

/-- Rescale all arc weights by a common positive factor while leaving the graph intact. -/
noncomputable def LearningGraph.scaleWeights (G : LearningGraph K V E)
    (factor : ℝ) (hf : 0 < factor) : LearningGraph K V E :=
  { G with weight := fun e => factor * G.weight e
           weight_pos := fun e => mul_pos hf (G.weight_pos e) }

/-- Rescaling weights preserves the same unit certificate flow. -/
def CertificateFlow.scaleWeights [Fintype E] {G : LearningGraph K V E}
    {input : X → K → A} {f : X → Bool} {x : X} (p : CertificateFlow G input f x)
    (factor : ℝ) (hf : 0 < factor) : CertificateFlow (G.scaleWeights factor hf) input f x :=
  ⟨p.mass, p.absorbed, p.mass_nonneg, p.absorbed_nonneg, p.absorbed_certificate, p.balance⟩

/-- The same positive rescaling balances both costs at their geometric mean.
The positive-cost parameter may be any common strictly positive energy bound. -/
theorem LearningGraph.exists_balanced_weights [Fintype E] {P : Type*}
    (G : LearningGraph K V E) (p : P → E → ℝ) (B : ℝ)
    (hneg : 0 < G.negativeCost) (hB : 0 < B) (hp : ∀ x, G.positiveCost (p x) ≤ B) :
    ∃ (factor : ℝ) (hf : 0 < factor),
      (G.scaleWeights factor hf).negativeCost = Real.sqrt (G.negativeCost * B) ∧
      ∀ x, (G.scaleWeights factor hf).positiveCost (p x) ≤ Real.sqrt (G.negativeCost * B) := by
  let c := Real.sqrt (G.negativeCost * B)
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos hneg hB)
  have hsq : c ^ 2 = G.negativeCost * B := Real.sq_sqrt (mul_pos hneg hB).le
  let factor := c / G.negativeCost
  have hf : 0 < factor := div_pos hc hneg
  refine ⟨factor, hf, ?_, ?_⟩
  · change (∑ e, factor * G.weight e) = c
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hneg.ne'
  · intro x
    change (∑ e, p x e ^ 2 / (factor * G.weight e)) ≤ c
    have hsum : (∑ e, p x e ^ 2 / (factor * G.weight e)) = G.positiveCost (p x) / factor := by
      rw [LearningGraph.positiveCost, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by rw [div_div, mul_comm (G.weight e)]
    have hbalance : c * factor = B := by
      change c * (c / G.negativeCost) = B
      rw [mul_div_assoc', ← pow_two, hsq, mul_comm]
      exact mul_div_cancel_right₀ _ hneg.ne'
    rw [hsum, div_le_iff₀ hf, hbalance]
    exact hp x

end Qatlib.Concepts.LearningGraphs.FlowComplexity
