/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LetterDifference
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral separation survives the two local graph types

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

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
open Function

/-- Equality for every one-letter change implies equality everywhere. -/
theorem invariant_constant {g : Base q → ℂ}
    (h : ∀ i u v, sameOff i u v → g u = g v) (u v : Base q) : g u = g v := by
  let x := fun (S : Finset (Fin 9)) (j : Fin 9) => if j ∈ S then v j else u j
  have ht (S : Finset (Fin 9)) : g u = g (x S) := by
    induction S using Finset.induction_on with
    | empty => simp [x]
    | @insert i S _ ih =>
      refine ih.trans (h i _ _ ?_)
      intro j hj
      simp [x,hj]
  simpa [x] using ht Finset.univ

variable {f : Base q × Label → ℂ}

/-- A sufficiently large shifted eigenvalue leaves no nonconstant
mode on the base. Orthogonality then makes every fiber sum vanish. -/
theorem no_base (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f)
    (ha : 56*q < |a+61|) (hz : ∑ i, f i = 0) (u : Base q) : totals f u = 0 := by
  have hc (v : Base q) : totals f v = totals f u :=
    invariant_constant (fun _ _ _ h => equal_at (full_lines he) ha h) v u
  have ht : ∑ v, totals f v = 0 := by rwa [Fintype.sum_prod_type] at hz
  rw [Finset.sum_congr rfl (fun v _ => hc v),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at ht
  have hn : 0 < Fintype.card (Base q) := Fintype.card_pos_iff.mpr ⟨u⟩
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

/-- With every fiber sum zero, the full operator acts only by
the adjacency of each degree-two piece. -/
theorem piece_only (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f)
    (hz : ∀ u, totals f u = 0) (u : Base q) (i : Label) :
    (a:ℂ)*f (u,i) = internal (fun b => f (u,b)) i := by
  have ht := congrFun he (u,i)
  rw [graph,expanded_action,Pi.smul_apply,smul_eq_mul,neighbors] at ht
  simp only [hz,Finset.sum_const_zero,zero_add] at ht
  exact ht.symm

/-- The internal spectrum stays in the interval [−2,2]. -/
theorem piece_level (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f)
    (hz : ∀ u, totals f u = 0) (hf : f ≠ 0) : |a| ≤ 2 := by
  obtain ⟨⟨u,i⟩,hu⟩ := Function.ne_iff.mp hf
  have hn : 0 < ‖f (u,i)‖ := norm_pos_iff.mpr hu
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f (u,j)‖)
    ⟨i,Finset.mem_univ _⟩
  have hp : 0 < ‖f (u,v)‖ := hn.trans_le (hv i (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hp
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,piece_only he hz,internal]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hv j
    (Finset.mem_univ _)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,piece_regular,Nat.cast_ofNat]

/-- Two-sided normalized bound for every nonprincipal eigenstate. -/
theorem level_bound (hq : 40 ≤ q) (he : (graph q).adjMatrix ℂ *ᵥ f = (a:ℂ) • f)
    (hz : ∑ i, f i = 0) (hf : f ≠ 0) :
    |a| ≤ 17/18*valency q := by
  refine le_trans ?_ (degree_margin hq)
  by_cases ha : 56*q < |a+61|
  · exact (piece_level he (no_base he ha hz) hf).trans (by linarith [(Nat.cast_nonneg
      (α := ℝ) q)])
  have hu := abs_le.mp (le_of_not_gt ha)
  rw [abs_le]
  constructor <;> linarith

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
