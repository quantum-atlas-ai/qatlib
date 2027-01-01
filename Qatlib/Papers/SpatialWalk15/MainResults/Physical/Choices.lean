/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EdgeNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting a step from a previously visited set of edges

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

omit [Fintype V] [DecidableEq V] in
/-- Given the current vertex, an unordered edge determines at most one
next vertex. -/
theorem step_injective (v : V) : Function.Injective (fun i : V => s(v,i)) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h|h
  · exact h.2
  exact h.2.trans h.1

/-- There are at most as many old choices as edges already seen. -/
theorem old_steps (v : V) (F : Finset (Sym2 V)) :
    (Finset.univ.filter fun i => s(v,i) ∈ F).card ≤ F.card :=
  Finset.card_le_card_of_injOn (fun i => s(v,i)) (fun _ hi => (Finset.mem_filter.mp hi).2)
    (step_injective v).injOn

/-- Sum of the weights of the possible extensions. An old edge costs
one and a new edge costs z. No restriction on z besides nonnegativity. -/
theorem next_weight (v : V) (F : Finset (Sym2 V)) (hz : 0 ≤ z) :
    ∑ i, z^(insert s(v,i) F).card ≤
      z^F.card * (F.card + (Fintype.card V:ℝ)*z) := by
  have hu : ∀ i : V, z^(insert s(v,i) F).card ≤
      z^F.card * ((if s(v,i) ∈ F then (1:ℝ) else 0)+z) := by
    intro i
    by_cases hi : s(v,i) ∈ F
    · rw [Finset.insert_eq_of_mem hi,ite_eq_left hi]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    rw [Finset.card_insert_of_notMem hi,ite_eq_right hi,zero_add,pow_succ]
  refine (Finset.sum_le_sum fun i _ => hu i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,Finset.card_univ]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr (old_steps v F)) _) (by positivity)

omit [Fintype V] in
/-- Prepending one edge changes the set of letters by insertion. -/
theorem letters_cons (e : Sym2 V) (f : Fin m → Sym2 V) :
    Finset.univ.image (Fin.cons e f : Fin (m+1) → Sym2 V) =
      insert e (Finset.univ.image f) := by
  ext b
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Fin.exists_fin_succ,Fin.cons_zero,
    Fin.cons_succ,Finset.mem_insert]
  rw [eq_comm (a := b)]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
