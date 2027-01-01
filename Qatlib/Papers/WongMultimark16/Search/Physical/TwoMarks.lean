/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ActiveSpace
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSymmetry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equal coherent marked amplitudes without an exchange automorphism

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- Every power of the symmetric adjacency is symmetric. -/
theorem symmetric_power (m n : ℕ) (i j : Vertex m) :
    (adjacency m ^ n) i j = (adjacency m ^ n) j i := by
  have ht : (adjacency m)ᵀ = adjacency m := by
    ext1 a b
    rw [transpose_apply,entries,entries]
    have he : b = Simplex.flip a ↔ a = Simplex.flip b := flip_iff
    exact if_congr (by rw [show (b.1 = a.1) = (a.1 = b.1) by exact propext eq_comm,
      show (b ≠ a) = (a ≠ b) by exact propext ne_comm,he]) rfl rfl
  have hs : (adjacency m ^ n)ᵀ = adjacency m ^ n := by rw [transpose_pow,ht]
  exact (congrArg (fun A => A j i) hs)

/-- Simultaneous relabeling of both arc endpoints preserves all free
walk counts. -/
theorem relabel_power (e : Equiv.Perm (Label m)) (n : ℕ) (i j : Vertex m) :
    (adjacency m ^ n) (action e i) (action e j) = (adjacency m ^ n) i j := by
  induction n generalizing i j with
  | zero => simp [one_apply]
  | succ n ih =>
    rw [pow_succ,mul_apply,mul_apply]
    exact Fintype.sum_equiv (action e).symm _ _ (fun k => by
      obtain ⟨l,rfl⟩ := (action e).surjective k
      rw [Equiv.symm_apply_apply,ih,invariant])

/-- All diagonal walk counts on the original graph agree. -/
theorem return_count (n : ℕ) (i j : Vertex m) :
    (adjacency m ^ n) i i = (adjacency m ^ n) j j := by
  obtain ⟨e,he⟩ := relabel i j
  simpa only [he] using (relabel_power e n i i).symm

/-- The unmarked powers take equal values at both marked vertices
when acting on their sum, even in the oriented chain. -/
theorem same_two (a b : Vertex m) (hab : a ≠ b) (n : ℕ) :
    op (adjacency m ^ n) (indicator {a,b}) a =
      op (adjacency m ^ n) (indicator {a,b}) b := by
  have hx : ∀ i j : Vertex m, op (adjacency m ^ n) (ket j) i = (adjacency m ^ n) i j := by
    intro i j
    rw [at_vertex,mulVec,dotProduct]
    simp [ket_at,mul_ite]
  rw [sum_kets,Finset.sum_pair hab,map_add,PiLp.add_apply,PiLp.add_apply,
    hx,hx,hx,hx,return_count n a b,symmetric_power m n a b,add_comm]

end Qatlib.Papers.WongMultimark16.Search.Physical
