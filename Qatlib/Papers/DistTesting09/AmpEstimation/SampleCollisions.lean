/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Papers.DistTesting09.MainResults.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Sample collisions in the distribution uniformity test

Section 4 of arXiv:0907.3920v1 bounds false rejection due to a repeated sample.
The iid law gives the exact mass of a collision at two different positions and
the union bound uses the number of unordered pairs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DistTesting09.AmpEstimation

open Qatlib.Papers.DistTesting09.MainResults.Defs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

/-- For distinct positions, the collision probability is the squared probability sum. -/
theorem positional_collision_mass {M N : ℕ} (p : FinDist (Fin N))
    (i j : Fin M) (hij : i ≠ j) :
    p.probEvent (fun draw : Fin M → Fin N => draw i = draw j) = ∑ x, (p.prob x)^2 := by
  have hx (x : Fin N) :
      p.probEvent (fun draw : Fin M → Fin N => draw i = x ∧ draw j = x) = (p.prob x)^2 := by
    have htt : (fun draw : Fin M → Fin N => ∀ k ∈ ({i,j} : Finset (Fin M)), draw k = x) =
        (fun draw => draw i = x ∧ draw j = x) := by
      funext draw
      apply propext
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        exact ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩
      · rintro ⟨hi,hj⟩ k (rfl|rfl)
        · exact hi
        · exact hj
    have h := FinDist.probOf_subset_product p (fun y : Fin N => y = x) ({i,j} : Finset (Fin M))
    have hfiltered :
        Finset.univ.filter (fun draw : Fin M → Fin N => ∀ k ∈ ({i,j} : Finset (Fin M)), draw k = x) =
          Finset.univ.filter (fun draw : Fin M → Fin N => draw i = x ∧ draw j = x) := by
      ext draw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.of_eq (congrFun htt draw)
    rw [hfiltered] at h
    have hf : Finset.univ.filter (fun y : Fin N => y = x) = {x} := by ext; simp
    rw [hf, Finset.sum_singleton, Finset.prod_insert (by simpa using hij), Finset.prod_singleton] at h
    simpa only [FinDist.probEvent, pow_two] using h
  calc
    _ = ∑ x, p.probEvent (fun draw : Fin M → Fin N => draw i = x ∧ draw j = x) := by
      unfold FinDist.probEvent
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro draw _
      by_cases he : draw i = draw j
      · simp only [he, and_self, ite_true]
        rw [Finset.sum_eq_single (draw j)]
        · simp
        · intro x _ hx
          simp [Ne.symm hx]
        · simp
      · rw [ite_eq_right he]
        symm
        apply Finset.sum_eq_zero
        intro x _
        rw [ite_eq_right (fun h : draw i = x ∧ draw j = x => he (h.1.trans h.2.symm))]
    _ = _ := Finset.sum_congr rfl (fun x _ => hx x)

/-- The probability of a collision is bounded by the number of unordered sample pairs times
the same-location probability, exactly the count used in the source uniformity test. -/
theorem sample_collision_bound {M N : ℕ} (p : FinDist (Fin N)) :
    p.probEvent (fun draw : Fin M → Fin N => ¬ Function.Injective draw) ≤
      ((M.choose 2 : ℕ) : ℝ) * ∑ x, (p.prob x)^2 := by
  let pairs : Finset (Fin M × Fin M) :=
    ((Finset.univ : Finset (Fin M)) ×ˢ Finset.univ).filter (fun e => e.1 < e.2)
  let enum := Fintype.equivFin ↥pairs
  let E (q : Fin (Fintype.card ↥pairs)) (draw : Fin M → Fin N) :=
    draw ((enum.symm q).1.1) = draw ((enum.symm q).1.2)
  have hlt (q : Fin (Fintype.card ↥pairs)) :
      (enum.symm q).1.1 < (enum.symm q).1.2 :=
    (Finset.mem_filter.mp (enum.symm q).property).2
  have hE : (fun draw : Fin M → Fin N => ¬ Function.Injective draw) =
      (fun draw => ∃ q, E q draw) := by
    funext draw
    apply propext
    constructor
    · intro hn
      by_contra! hf
      apply hn
      intro i j he
      by_contra hij
      rcases lt_or_gt_of_ne hij with h | h
      · let pair : ↥pairs := ⟨(i,j), by simp [pairs,h]⟩
        exact hf (enum pair) (by simpa [E,pair] using he)
      · let pair : ↥pairs := ⟨(j,i), by simp [pairs,h]⟩
        exact hf (enum pair) (by simpa [E,pair] using he.symm)
    · rintro ⟨k,hk⟩ hi
      exact (hlt k).ne (hi hk)
  have hprob : p.probEvent (fun draw : Fin M → Fin N => ¬ Function.Injective draw) =
      p.probEvent (fun draw => ∃ q, E q draw) := by
    unfold FinDist.probEvent
    apply congrArg (fun (s : Finset (Fin M → Fin N)) => ∑ r ∈ s, p.probOf r)
    ext draw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.of_eq (congrFun hE draw)
  rw [hprob]
  apply (FinDist.union_bound p E).trans
  simp_rw [show ∀ q, p.probEvent (E q) = ∑ x, (p.prob x)^2 from
    fun q => positional_collision_mass p _ _ (hlt q).ne]
  have hCard : Fintype.card ↥pairs = M.choose 2 := by
    rw [Fintype.card_coe]
    simpa [pairs] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin M))))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hCard, nsmul_eq_mul]

/-- The uniform case of the source birthday bound. -/
theorem uniform_sample_collisions {M N : ℕ} [NeZero N] :
    (uniform N).probEvent (fun draw : Fin M → Fin N => ¬ Function.Injective draw) ≤
      ((M.choose 2 : ℕ) : ℝ) / (N:ℝ) := by
  apply (sample_collision_bound (uniform N)).trans
  simp only [uniform_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  exact le_rfl

end Qatlib.Papers.DistTesting09.AmpEstimation
