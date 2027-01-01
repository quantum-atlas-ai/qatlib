/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Exchangeable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From uniform control of the fraction to a predetermined site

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

omit [DecidableEq V] in
/-- A tally never exceeds the order of the graph. -/
theorem tally_le (P : V → Prop) : tally P ≤ Fintype.card V := by
  rw [tally,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- The finite graph mean distributes over addition. -/
theorem mean_add (p : unitInterval) (f g : SimpleGraph V → ℝ) :
    mean p (fun G => f G + g G) = mean p f + mean p g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

/-- Probability for a fixed vertex when few vertices can succeed on
each graph outside a common exceptional event. -/
theorem exchange_bound (p : unitInterval) (P : SimpleGraph V → V → Prop)
    (he : ∀ (e : Equiv.Perm V) G i, P G i ↔ P (relabel e G) (e i))
    (Q : SimpleGraph V → Prop) (ha : 0 ≤ a)
    (hg : ∀ G, Q G → tally (P G) ≤ a*Fintype.card V) (i : V) :
    chance p {G | P G i} ≤ a+chance p {G | ¬ Q G} := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  let S := {G | ¬ Q G}
  let f := fun G => if G ∈ S then (1:ℝ) else 0
  have ht : ∀ G, tally (P G) ≤ a*(Fintype.card V:ℝ)+(Fintype.card V:ℝ)*f G := by
    intro G
    by_cases h : Q G
    · have hu : G ∉ S := fun hs => hs h
      rw [show f G = 0 from ite_eq_right hu,mul_zero,add_zero]
      exact hg G h
    rw [show f G = 1 from ite_eq_left (show G ∈ S from h),mul_one]
    exact (tally_le _).trans (le_add_of_nonneg_left (by positivity))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card V by positivity)
  rw [← fixed_mark_tally p P he i]
  refine (mean_mono p ht).trans_eq ?_
  rw [mean_add,mean_const,mean_mul,chance_mean,mul_add,mul_comm (Fintype.card V:ℝ) a]
  apply congrArg (fun g => a*(Fintype.card V:ℝ)+(Fintype.card V:ℝ)*mean p g)
  funext G
  by_cases hQ : Q G <;> simp [f,S,hQ]

/-- Jumping rates that may depend on the entire unmarked graph, but
whose definition is unchanged by renaming the vertices. -/
def RateInvariant (γ : SimpleGraph V → ℝ) :=
  ∀ (e : Equiv.Perm V) G, γ (relabel e G) = γ G

omit [Fintype V] [DecidableEq V] in
/-- A constant rate in particular respects relabeling. -/
theorem constant_rate (x : ℝ) : RateInvariant (fun _ : SimpleGraph V => x) :=
  fun _ _ => rfl

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
