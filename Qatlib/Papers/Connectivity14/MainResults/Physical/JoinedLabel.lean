/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Symmetry
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An arbitrary mark on either side of the bridge

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- Exchange the two cliques. -/
def swap (m : ℕ) : Equiv.Perm (Vertex m) where
  toFun v := (!v.1,v.2)
  invFun v := (!v.1,v.2)
  left_inv v := by simp
  right_inv v := by simp

/-- Both clique blocks and the bridge respect the symmetry. -/
theorem swap_adj (j : Fin m) (u v : Vertex m) :
    adjacency j (swap m u) (swap m v) = adjacency j u v := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,l⟩
  cases p <;> cases q <;> simp [swap,adjacency,block,bridge]
  all_goals simp [Matrix.one_apply]

/-- Endpoint degrees are also preserved. -/
theorem swap_lap (j : Fin m) (u v : Vertex m) :
    laplacian j (swap m u) (swap m v) = laplacian j u v := by
  simp only [laplacian,Matrix.sub_apply,swap_adj,diagonal_apply,degree,
    EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- Reindexing the initial uniform amplitudes leaves them invariant. -/
theorem swap_start (v : Vertex m) : start m (swap m v) = start m v := by rw [uniform,uniform]

/-- Exact finite-size peak bound for every nonbridge target on either
side, directly in terms of the physically marked register. -/
theorem any_mark (j : Fin m) (v : Vertex m) (hv : v.2 ≠ j) :
    |‖walk ((-(1/(m:ℂ))) • adjacency j - mark v) (time m) (start m) v‖^2 - 1/2| ≤
      6*Real.pi/(m:ℝ) ∧
    |‖walk ((1/(m:ℂ)) • laplacian j - mark v) (time m) (start m) v‖^2 - 1/2| ≤
      6*Real.pi/(m:ℝ) := by
  rcases v with ⟨_ | _,i⟩
  · exact actual (i:=i) hv
  · have ha := marked_equiv ((-(1/(m:ℂ))) • adjacency j) (swap m) (time m) (false,i)
      (fun x y => by rw [Matrix.smul_apply,Matrix.smul_apply,swap_adj]) swap_start
    have hb := marked_equiv ((1/(m:ℂ)) • laplacian j) (swap m) (time m) (false,i)
      (fun x y => by rw [Matrix.smul_apply,Matrix.smul_apply,swap_lap]) swap_start
    rw [show (true,i) = swap m (false,i) from rfl,ha,hb]
    exact actual (i:=i) hv

/-- There are N−2 eligible targets. -/
theorem eligible (j : Fin m) :
    (Finset.univ.filter (fun v : Vertex m => v.2 ≠ j)).card =
      Fintype.card (Vertex m) - 2 := by
  have he := Finset.card_filter_add_card_filter_not
    (s:=Finset.univ) (fun v : Vertex m => v.2 = j)
  have ha : Finset.univ.filter (fun v : Vertex m => v.2 = j) = {(false,j),(true,j)} := by
    ext ⟨p,i⟩
    cases p <;> simp
  rw [ha,Finset.card_univ] at he
  have hs : ({(false,j),(true,j)} : Finset (Vertex m)).card = 2 := by simp
  rw [hs] at he
  exact Nat.eq_sub_of_add_eq' he

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
