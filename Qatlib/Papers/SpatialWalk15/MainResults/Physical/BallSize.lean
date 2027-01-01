/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ParentMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Growth control before and after exposing a single edge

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
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}


/-- Maximum degree control on a graph, with a real bound. -/
def Capped (G : SimpleGraph V) (d : ℝ) := ∀ v, valence G v ≤ d

omit [DecidableEq V] in
/-- Deletion cannot increase a degree. -/
theorem Capped.erase_le (h : Capped G d) (v w : V) : Capped (erase G v w) d := by
  intro k
  refine le_trans ?_ (h k)
  rw [valence_eq,valence_eq]
  exact Nat.cast_le.mpr (degree_le_of_le (G.deleteEdges_le _))

/-- One layer of growth is bounded by adjoining all neighbors. -/
theorem ball_step [DecidableRel G.Adj] (i : V) (r : ℕ) :
    ball G i (r+1) ⊆ ball G i r ∪ (ball G i r).biUnion (fun w => G.neighborFinset w) := by
  intro v hv
  rw [in_ball,reaches] at hv
  rcases hv with h|⟨w,hw,he⟩
  · exact Finset.mem_union_left _ (in_ball.mpr h)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,in_ball.mpr hw,by rwa [mem_neighborFinset]⟩)

omit [DecidableEq V] in
/-- The finite ball has size at most (1+d)^r without any assumption
on cycles or connectedness. -/
theorem Capped.ball_card (h : Capped G d) (i : V) (r : ℕ) :
    ((ball G i r).card:ℝ) ≤ (1+d)^r := by
  have hd : 0 ≤ d := (show 0 ≤ valence G i by rw [valence_eq]; positivity).trans (h i)
  induction r with
  | zero =>
    have he : ball G i 0 = {i} := by ext v; simp [in_ball,reaches]
    rw [he,Finset.card_singleton,Nat.cast_one,pow_zero]
  | succ r ih =>
    have ht := Finset.card_le_card (ball_step (G := G) i r)
    have hu := ht.trans (Finset.card_union_le _ _)
    have hf := hu.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hv : ((ball G i (r+1)).card:ℝ) ≤
        (ball G i r).card + ∑ j ∈ ball G i r, valence G j := by
      simp only [valence_eq]
      simp only [card_neighborFinset_eq_degree] at hf
      exact_mod_cast hf
    have hl := Finset.sum_le_sum (s := ball G i r) fun j _ => h j
    rw [Finset.sum_const,nsmul_eq_mul] at hl
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih hd]

omit [DecidableEq V] in
/-- The number of ordered pairs of sites inside the ball. -/
theorem pairs_inside (G : SimpleGraph V) (i : V) (R : ℕ) :
    ∑ v : V, ∑ w : V,
      (if reaches G i R v ∧ reaches G i R w then (1:ℝ) else 0) =
      ((ball G i R).card:ℝ)^2 := by
  let B := ball G i R
  have he (v w : V) : (if reaches G i R v ∧ reaches G i R w then (1:ℝ) else 0) =
      (if v ∈ B then (1:ℝ) else 0)*(if w ∈ B then 1 else 0) := by
    simp only [B,in_ball]
    split_ifs <;> simp_all
  simp_rw [he,← Finset.mul_sum,← Finset.sum_mul]
  rw [sq,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
