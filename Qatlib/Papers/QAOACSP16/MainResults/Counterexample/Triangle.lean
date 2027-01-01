/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Counterexample.Clique
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Edge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A physical contradiction to Eq. (5.2)

At the displayed angles the odd-subset sum vanishes on every
binary scope, independently of all its cosine averages. The
actual signed readout in the triangle equals −1/2. The two
exterior fields share the third site despite Definition 4.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Counterexample

open PredicateFour.CSPModel PredicateFour.Typicality
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOAOrig14.MainResults
open scoped Classical

variable {V : Type} [DecidableEq V]

/-- Right side of the identity in (5.2), keeping each exterior
cosine average as an arbitrary input. -/
def oddFormula (S : Finset V) (a β γ : ℝ) (corr : Finset V → ℝ) : ℂ :=
  (a : ℂ) * Real.sin (2*γ*a) *
    ∑ F ∈ S.powerset with Odd F.card, -(Complex.I^(F.card+1)) *
      (Real.cos (2*β) : ℂ)^(S.card-F.card) * (Real.sin (2*β) : ℂ)^F.card * corr F

omit [DecidableEq V] in
/-- For a binary predicate each summand contains cos(2β). -/
theorem odd_zero {S : Finset V} (hs : S.card = 2) (a γ : ℝ) (corr : Finset V → ℝ) :
    oddFormula S a (Real.pi/4) γ corr = 0 := by
  unfold oddFormula
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun F hF => ?_
  obtain ⟨hm,k,hk⟩ := Finset.mem_filter.mp hF
  have hle := Finset.card_le_card (Finset.mem_powerset.mp hm)
  rw [show S.card - F.card = 1 by omega,show (2:ℝ)*(Real.pi/4)=Real.pi/2 by ring,
    Real.cos_pi_div_two]
  simp

/-- The Hamiltonian retaining just the two-variable monomials. -/
def truncated [Fintype V] (X : CSPInstance V) (z : V → Bool) :=
  ∑ i, -charFun (X.con i).scope z / 2

/-- Only a constant distinguishes the truncated and full costs. -/
theorem truncated_cut [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (h : 0 < G.edgeFinset.card) :
    truncated (ofGraph G h) = fun z => cut G.edgeFinset z + (-((ofGraph G h).m:ℝ)/2) := by
  funext z
  rw [← value G h,truncated,satValue]
  simp_rw [full]
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_neg_distrib]
  ring

private theorem translated [Fintype V] (c f : (V → Bool) → ℝ) (β γ b : ℝ) :
    ∑ z, probability (OneStep.single β) (OneStep.single γ) (fun x => c x+b) z * f z =
    ∑ z, probability (OneStep.single β) (OneStep.single γ) c z * f z := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  rw [← expectation_born,← expectation_born]
  simpa only [one_mul] using affine_cost (OneStep.single β) (OneStep.single γ) c
    (fun x => (f x : ℂ)) 1 b

private theorem edge_score :
    Graph.edgeScore (clique 2) (OneStep.single (Real.pi/4)) (OneStep.single (Real.pi/2))
      s(0,1) = 0 := by
  have ha : (clique 2).Adj 0 1 := by simp [clique]
  have hc : Cubic.commonCount (clique 2) s(0,1) = 1 := by
    rw [Cubic.commonCount_mk]
    decide +kernel
  rw [OneStep.arbitrary_edge _ _ ha,clique_degree,clique_degree,hc,OneStep.formula,
    show (2:ℝ)*(Real.pi/4) = Real.pi/2 by ring,show (2:ℝ)*(Real.pi/2) = Real.pi by ring,
    Real.sin_pi_div_two,Real.cos_pi_div_two,Real.cos_pi]
  norm_num

/-- Triangle of three full-scope negative XOR clauses. -/
abbrev triangle := completeInstance (D := 2) (by decide)

/-- Signed nonconstant contribution of the edge joining sites 0 and 1,
with the actual truncated cost evolution followed by the mixer. -/
def triangleReadout : ℝ :=
  ∑ z, probability (OneStep.single (Real.pi/4)) (OneStep.single (Real.pi/2))
    (truncated triangle) z * (-charFun {(0 : Fin 3),1} z / 2)

/-- Direct computation from the full-register edge identity,
including its common-neighbor term. -/
theorem triangle_value : triangleReadout = -1/2 := by
  have he (z : Fin 3 → Bool) : charFun {(0:Fin 3),1} z = parity z s(0,1) := by
    rw [charFun,Finset.prod_insert (by decide),Finset.prod_singleton,parity_mk]
    cases h₀ : z 0 <;> cases h₁ : z 1 <;>
      norm_num [PredicateFour.CSPFamily.sgn,Qatlib.Papers.QAOADepthCut22.MainResults.Definitions.sgn]
  have h := edge_score
  unfold Graph.edgeScore at h
  unfold triangleReadout triangle completeInstance
  rw [truncated_cut,translated]
  simp only [he,← mul_div_assoc,mul_neg,← Finset.sum_div,Finset.sum_neg_distrib]
  linarith

/-- Definition 4 holds, but Eq. (5.2) fails for every possible
choice of its remaining cosine factors on the marked edge. -/
theorem equation52_counterexample (corr : Finset (Fin 3) → ℝ) :
    NoOverlapping triangle ∧ BoundedDegree triangle 2 ∧
      (triangleReadout : ℂ) ≠ oddFormula {0,1} (-1/2) (Real.pi/4) (Real.pi/2) corr := by
  refine ⟨(clique_hypotheses (D := 2) (by decide)).1,
    (clique_hypotheses (D := 2) (by decide)).2.1,?_⟩
  rw [triangle_value,odd_zero (by decide)]
  norm_num

end Qatlib.Papers.QAOACSP16.MainResults.Counterexample
