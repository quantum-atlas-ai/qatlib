/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Frozen
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Isolating the full coefficients in the frozen polynomial

The first inequality of (6.14) is obtained by projecting onto the
derivative supports of the active terms. This requires that no
selected scope be a subset of a different scope.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy Dependence Bonami

variable {V : Type} {m : ℕ}

/-- Incomparable scopes are enough to prevent a larger table from
contributing to a smaller table's leading derivative projection. -/
def Separate (R : Fin m → Finset V) := ∀ i t, i ≠ t → ¬ R i ⊆ R t

/-- Pairwise intersection size at most one implies incomparability
when all scopes have cardinality at least two. -/
theorem separate [DecidableEq V] {R : Fin m → Finset V}
    (h₂ : ∀ i, 2 ≤ (R i).card)
    (h₁ : ∀ i t, i ≠ t → (R i ∩ R t).card ≤ 1) : Separate R := by
  intro i t hit hs
  have h := h₁ i t hit
  rw [Finset.inter_eq_left.mpr hs] at h
  exact (show ¬(2:ℕ) ≤ 1 by decide) ((h₂ i).trans h)

variable [Fintype V] [DecidableEq V] {P : Type} [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (r : V → Bool) (j : V) (ω : Fin F.m → P) {k : ℕ}
variable (h₂ : ∀ i, 2 ≤ (F.scope i).card) (hs : Separate F.scope)
include h₂ hs

/-- Exact coefficient at the derivative set of the i-th active term. -/
theorem derivative_coeff {i : Fin F.m} (hi : i ∈ active F.scope r j) :
    Walsh.coeff (frozen F r j ω) ((F.scope i).erase j) =
      Walsh.coeff (F.pred i (ω i)).val (F.scope i) := by
  have hj := site F.scope hi
  have hn : ((F.scope i).erase j).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem hj]
    have := h₂ i
    omega
  have he (t : Fin F.m) :
      Walsh.coeff (MeanRule.deviation (F.pred t (ω t)) j) ((F.scope i).erase j) =
        Walsh.coeff (F.pred t (ω t)).val (F.scope i) := by
    rw [MeanRule.projection _ _ hn,ite_eq_right (Finset.notMem_erase _ _),Finset.insert_erase hj]
  rw [frozen_eq,Walsh.sum (active F.scope r j)
    (fun t => MeanRule.deviation (F.pred t (ω t)) j),
    Finset.sum_eq_single_of_mem i hi,he]
  intro t _ hti
  rw [he]
  exact Walsh.outside _ (by rw [F.pred_scope];exact hs i t hti.symm)

/-- First half of (6.14), for the fixed sampled tables. -/
theorem variance_projection :
    (∑ i ∈ active F.scope r j, Walsh.coeff (F.pred i (ω i)).val (F.scope i) ^ 2) ≤
      uniformCube.variance (frozen F r j ω) := by
  let A := active F.scope r j
  let g (i : Fin F.m) := (F.scope i).erase j
  have he : Set.InjOn g (A : Set (Fin F.m)) := by
    intro i hi t ht h
    have hh := congrArg (fun S => insert j S) h
    simp only [g,Finset.insert_erase (site F.scope (show i ∈ A from hi)),
      Finset.insert_erase (site F.scope (show t ∈ A from ht))] at hh
    by_contra hne
    exact hs i t hne hh.subset
  rw [frozen_variance,parseval]
  let f (T : Finset V) := Walsh.coeff (frozen F r j ω) T ^ 2
  refine le_trans (b := ∑ T ∈ A.image g, f T) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image he]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  exact congrArg (· ^ 2) (derivative_coeff F r j ω h₂ hs hi).symm

/-- The two inequalities of (6.14), including the printed
single-exponential dependence on the arity. -/
theorem equation614 (hw : F.BoundedArity k)
    (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
    (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0) :
    let s := ∑ i ∈ active F.scope r j, Walsh.coeff (F.pred i (ω i)).val (F.scope i) ^ 2
    (1/(4:ℝ)^k) * (active F.scope r j).card ≤ s ∧
      s ≤ uniformCube.variance (frozen F r j ω) := by
  intro s
  refine ⟨?_,variance_projection F r j ω h₂ hs⟩
  have h (i : Fin F.m) :
      1/(4:ℝ)^k ≤ Walsh.coeff (F.pred i (ω i)).val (F.scope i) ^ 2 :=
    Walsh.square_floor (F.pred i (ω i)) (hb i (ω i))
      (by rw [F.pred_scope];exact hw i) (htop i _)
  exact le_trans (le_of_eq (by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]))
    (Finset.sum_le_sum (s := active F.scope r j) fun i _ => h i)

end Qatlib.Papers.QAOACSP16.MainResults.Arity
