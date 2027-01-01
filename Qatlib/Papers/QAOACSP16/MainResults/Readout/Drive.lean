/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent signed monomials in the preparation Hamiltonian

The selected supports are fixed in advance of the draw. They
may be proper subsets of the original scopes and may be equal
for different clauses. Neither restriction changes the product
formula for the phase.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Readout

open PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QAOAOrig14.MainResults

/-- One independently sampled coefficient per selected monomial. -/
structure Drive (V P : Type) [Fintype P] (m : ℕ) where
  /-- Predetermined nonempty supports of the selected terms. -/
  support : Fin m → Finset V
  /-- A constant phase is omitted. -/
  active : ∀ i, (support i).Nonempty
  /-- Selection law at each constraint. -/
  law : Fin m → FinDist P
  /-- Real coefficient of the selected term. -/
  amplitude : Fin m → P → ℝ

namespace Drive

variable {V P : Type} [Fintype P] {m D : ℕ} (A : Drive V P m)

/-- Independent product distribution of the constraint parameters. -/
def samples [DecidableEq P] := independentSampleLaw A.law

/-- The diagonal cost in Eqs. (4.2), (4.20) and (A.2). -/
def cost (ω : Fin m → P) (x : V → Bool) :=
  ∑ i, A.amplitude i (ω i) * charFun (A.support i) x

/-- No nondegeneracy is implicit in this expectation condition. -/
def centered : Prop := ∀ i, (A.law i).expect (A.amplitude i) = 0

/-- Normalization satisfied by all nonconstant Boolean projections. -/
def bounded : Prop := ∀ i p, |A.amplitude i p| ≤ 1/2

/-- Second moment, also the variance for a centered coefficient. -/
def second (i : Fin m) := (A.law i).expect fun p => A.amplitude i p ^ 2

/-- Single cosine factor from a neighboring clause. -/
def cosine (i : Fin m) (γ : ℝ) :=
  (A.law i).expect fun p => Real.cos (2*γ*A.amplitude i p)

/-- Phase after the sign change of a monomial. -/
def turn (i : Fin m) (γ : ℝ) (x : V → Bool) (p : P) :=
  Complex.exp (Complex.I * (↑(2*γ*A.amplitude i p * charFun (A.support i) x) : ℂ))

variable [DecidableEq V]

/-- All indices containing a site, counted with multiplicity
when different constraints select the same support. -/
def atSite (v : V) := Finset.univ.filter fun i => v ∈ A.support i

/-- Occurrence bound on the selected scopes. -/
def degree (d : ℕ) : Prop := ∀ v, (A.atSite v).card ≤ d

/-- Indices whose selected term changes sign under the flip F. -/
def crossed (F : Finset V) :=
  Finset.univ.filter fun i => Odd (A.support i ∩ F).card

/-- The other sign-changing terms in the cost of a marked clause. -/
def rest (u : Fin m) (F : Finset V) := (A.crossed F).erase u

/-- An incident term is changed by one flip at that site. -/
theorem single (v : V) : A.crossed {v} = A.atSite v := by
  ext e
  by_cases h : v ∈ A.support e
  · simp [crossed,atSite,Finset.inter_singleton_of_mem h,h]
  · simp [crossed,atSite,Finset.inter_singleton_of_notMem h,h]

/-- A single-site flip leaves at most D other factors. -/
theorem rest_single (hd : A.degree (D+1)) {u : Fin m} {v : V} (hv : v ∈ A.support u) :
    (A.rest u {v}).card ≤ D := by
  rw [rest,single,Finset.card_erase_of_mem (show u ∈ A.atSite v by simp [atSite,hv])]
  have := hd v
  omega

/-- Every changed clause belongs to the union of the incident lists. -/
theorem rest_size (hd : A.degree D) (u : Fin m) (F : Finset V) :
    (A.rest u F).card ≤ F.card * D := by
  have h : A.rest u F ⊆ F.biUnion A.atSite := by
    intro i hi
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    obtain ⟨v,hv⟩ : (A.support i ∩ F).Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.mem_biUnion.mpr ⟨v,(Finset.mem_inter.mp hv).2,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_inter.mp hv).1⟩⟩
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hd v)

/-- The actual cost difference factors over precisely the odd
intersections, without any acyclicity assumption. -/
theorem phase (γ : ℝ) (ω : Fin m → P) (x : V → Bool) (F : Finset V) :
    OneStep.phase (A.cost ω) γ x (flip F x) = ∏ i ∈ A.crossed F, A.turn i γ x (ω i) := by
  have hd : A.cost ω x - A.cost ω (flip F x) =
      ∑ i ∈ A.crossed F, 2 * A.amplitude i (ω i) * charFun (A.support i) x := by
    rw [cost,cost,← Finset.sum_sub_distrib,crossed,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub,flip_difference]
    split <;> ring
  rw [OneStep.phase,hd,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold turn
  push_cast
  congr 1
  ring

end Drive

end Qatlib.Papers.QAOACSP16.MainResults.Readout
