/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Performance.MeanGain
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A predetermined selection for nonconstant Boolean predicates

The support maximizing the expected squared coefficient is chosen
at each constraint from its law, before the draw. A difference of
one between two values supplies a quantitative lower bound even
when no entire-scope coefficient is present. This repairs the
choice in Appendix A without conditioning on the sampled sign.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {k : ℕ}

/-- The predicate takes both Boolean values. -/
def varies (Q : Predicate V) := ∃ x y, Q.val x = 1 ∧ Q.val y = 0

/-- A one-unit variation forces nonconstant Fourier mass. -/
theorem variation_bound (Q : Predicate V) (h : varies Q) (hk : Q.scope.card ≤ k) :
    1 ≤ 4 * (2:ℝ)^k *
      ∑ S ∈ Q.scope.powerset.erase ∅, Walsh.coeff Q.val S ^ 2 := by
  obtain ⟨x,y,hx,hy⟩ := h
  let L := Q.scope.powerset.erase ∅
  let a (S : Finset V) := Walsh.coeff Q.val S
  let f (S : Finset V) := a S * (charFun S x - charFun S y)
  have he : ∑ S ∈ L, f S = 1 := by
    have ht : ∑ S ∈ Q.scope.powerset, f S = 1 := by
      simp only [f,a,mul_sub,Finset.sum_sub_distrib,Walsh.expansion,hx,hy,sub_zero]
    rw [← Finset.sum_erase_add _ _ (show ∅ ∈ Q.scope.powerset by simp)] at ht
    have h₀ : f ∅ = 0 := by simp [f,charFun]
    rwa [h₀,add_zero] at ht
  have hc : (L.card : ℝ) ≤ (2:ℝ)^k := by
    have hl : L.card ≤ 2^k := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast hl
  have hf : ∑ S ∈ L, f S ^ 2 ≤ 4 * ∑ S ∈ L, a S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsq : (charFun S x - charFun S y)^2 ≤ 4 := by
      rcases PredicateFour.FamilySupport.charFun_eq_one_or_neg_one S x with hx|hx <;>
        rcases PredicateFour.FamilySupport.charFun_eq_one_or_neg_one S y with hy|hy <;>
        norm_num [hx,hy]
    unfold f
    rw [mul_pow,mul_comm 4]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hs := sq_sum_le_card_mul_sum_sq (s := L) (f := f)
  rw [he,one_pow] at hs
  exact (hs.trans (mul_le_mul hc hf (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))).trans_eq (by dsimp only [L,a];ring)

/-- A distribution-independent second-moment floor at arity k. -/
def floorMass (k : ℕ) : ℝ := 1 / (4 * 2^k * 2^k)

/-- The lower bound does not shrink with the degree or instance size. -/
theorem floorMass_pos (k : ℕ) : 0 < floorMass k := by unfold floorMass;positivity

/-- Among the nonempty subsets of a fixed scope, a maximizer of
the expected squared coefficient has a uniform variance floor. -/
theorem best_support (hw : F.BoundedArity k) (i : Fin F.m)
    (hn : ∀ p, varies (F.pred i p)) :
    ∃ S : Finset V, S.Nonempty ∧ S ⊆ F.scope i ∧
      floorMass k ≤ F.law.expect (fun p => factor F i S p ^ 2) := by
  let L := (F.scope i).powerset.erase ∅
  let a (S : Finset V) := F.law.expect (fun p => factor F i S p ^ 2)
  have he : 1 ≤ 4 * (2:ℝ)^k * ∑ S ∈ L, a S := by
    calc
      _ = ∑ p, F.law.prob p * 1 := by simp [F.law.sum_one]
      _ ≤ ∑ p, F.law.prob p * (4 * (2:ℝ)^k * ∑ S ∈ L, factor F i S p ^ 2) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (F.law.nonneg p)
        have h := variation_bound (F.pred i p) (hn p) (k := k) (by rw [F.pred_scope];exact hw i)
        rw [F.pred_scope] at h
        exact h
      _ = _ := by
        simp only [a,FinDist.expect,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          mul_left_comm _ _ _
  have hL : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at he
    norm_num at he
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image L a hL
  obtain ⟨hnS,hsub⟩ := Finset.mem_erase.mp hS
  refine ⟨S,Finset.nonempty_iff_ne_empty.mpr hnS,Finset.mem_powerset.mp hsub,?_⟩
  have hs : ∑ T ∈ L, a T ≤ (2:ℝ)^k * a S := by
    have hcard : L.card ≤ 2^k := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hw i)
    have hl := Finset.sum_le_card_nsmul L a (a S) hm
    rw [nsmul_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (Finset.sum_nonneg fun p _ => mul_nonneg (F.law.nonneg p) (sq_nonneg _)))
  rw [floorMass,div_le_iff₀' (by positivity),mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- Fix one term per law, independent of the realized instance.
No pairwise disjointness or distinctness of the chosen terms
is required. -/
theorem choose_supports (hw : F.BoundedArity k) (hn : ∀ i p, varies (F.pred i p)) :
    ∃ T : Selection F, floorMass k * F.m ≤ T.mass := by
  choose S hS using fun i => best_support hw i (hn i)
  let T : Selection F := ⟨S,fun i => (hS i).1,fun i => (hS i).2.1⟩
  exact ⟨T,T.mass_lower fun i => (hS i).2.2⟩

end Qatlib.Papers.QAOACSP16.MainResults.Selection
