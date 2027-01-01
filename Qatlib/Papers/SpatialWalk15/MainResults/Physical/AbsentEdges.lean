/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutTrap
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseNetwork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact conditioning probabilities for the communication protocols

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
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Exact probability of a prescribed pattern of missing edges. -/
theorem absent_bits (p : unitInterval) (S : Finset (EdgeIndex V)) :
    chance p {G : SimpleGraph V | ∀ e ∈ S, bits G e = false} = (1-(p:ℝ))^S.card := by
  let f := fun e : EdgeIndex V => fun b : Bool => if e ∈ S → b = false then (1:ℝ) else 0
  have he (G : SimpleGraph V) : (if (∀ e ∈ S, bits G e = false) then (1:ℝ) else 0) =
      ∏ e, f e (bits G e) := by
    by_cases hh : ∀ e ∈ S, bits G e = false
    · rw [ite_eq_left hh]
      exact (Finset.prod_eq_one fun e _ => ite_eq_left (hh e)).symm
    rw [ite_eq_right hh]
    push Not at hh
    obtain ⟨e,h₁,h₂⟩ := hh
    exact (Finset.prod_eq_zero (Finset.mem_univ e)
      (show f e (bits G e) = 0 from ite_eq_right (fun h => h₂ (h h₁)))).symm
  have ht (e : EdgeIndex V) : (p:ℝ)*f e true+(1-p:ℝ)*f e false =
      if e ∈ S then (1-(p:ℝ)) else 1 := by
    by_cases hm : e ∈ S <;> simp [f,hm]
  rw [chance_mean]
  refine Eq.trans (b := mean p (fun G => ∏ e, f e (bits G e))) ?_ ?_
  · apply congrArg (mean p)
    funext G
    rw [← he]
    simp only [Set.mem_ofPred_eq]
    split <;> rfl
  rw [independent_edges p f]
  simp_rw [ht]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

/-- Probability that a prescribed pair is eligible for transfer. -/
theorem eligible_pair (p : unitInterval) (hi : i ≠ j) :
    chance p {G : SimpleGraph V | ¬ G.Adj i j} = 1-(p:ℝ) := by
  let e : EdgeIndex V := ⟨s(i,j),by simpa using hi⟩
  simpa [bits,e] using absent_bits p ({e} : Finset (EdgeIndex V))

/-- Probability that three distinct prescribed sites are eligible. -/
theorem eligible_triple (p : unitInterval) (hl : l ≠ i) (hr : l ≠ j) (hi : i ≠ j) :
    chance p {G : SimpleGraph V | Triple G l i j} = (1-(p:ℝ))^3 := by
  let e : EdgeIndex V := ⟨s(l,i),by simpa using hl⟩
  let f : EdgeIndex V := ⟨s(l,j),by simpa using hr⟩
  let g : EdgeIndex V := ⟨s(i,j),by simpa using hi⟩
  have h₁ : e ≠ f := by
    intro he
    have ht : s(l,i) = s(l,j) := congrArg Subtype.val he
    simp [hi,hr] at ht
  have h₂ : e ≠ g := by
    intro he
    have ht : s(l,i) = s(i,j) := congrArg Subtype.val he
    simp [hl,hr] at ht
  have h₃ : f ≠ g := by
    intro he
    have ht : s(l,j) = s(i,j) := congrArg Subtype.val he
    simp [hl,hr] at ht
  have hu := absent_bits p ({e,f,g} : Finset (EdgeIndex V))
  rw [show ({e,f,g} : Finset (EdgeIndex V)).card = 3 by simp [h₁,h₂,h₃]] at hu
  simpa [Triple,hl,hr,hi,e,f,g,bits] using hu

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
