/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LiftAdversary20.MainResults.AdversaryBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Qatlib.Papers.LiftAdversary20.MainResults

noncomputable section

/-- The row sum of an explicit two-coordinate weight scheme. -/
example : rowSum (fun _ i => if i = (0 : Fin 2) then (2 : ℝ) else 3) (fun _ => false) = 5 := by
  norm_num [rowSum, Fin.sum_univ_two]

/-- The Boolean identity on one bit, as a total function. -/
private def identity₁ : PartialBoolFun 1 := ⟨Set.univ, fun x => x 0⟩

/-- The weight scheme that puts weight one on every coordinate. -/
private def allOnes : (Fin 1 → Bool) → Fin 1 → ℝ := fun _ _ => 1

/-- The two inputs of the one-bit identity take different values. -/
private theorem identity₁_values :
    identity₁.value (fun _ => true) ≠ identity₁.value (fun _ => false) := by
  simp [identity₁]

/-- The all-one scheme has row sum one. -/
private theorem allOnes_rowSum (x : Fin 1 → Bool) : rowSum allOnes x = 1 := by
  simp [rowSum, allOnes]

/-- The all-one scheme is feasible for the positive-weight adversary on the
one-bit identity. -/
private theorem allOnes_advFeasible : AdvFeasible identity₁ allOnes := by
  refine ⟨fun _ _ => by norm_num [allOnes], fun x hx _ => absurd (Set.mem_univ x) hx, ?_⟩
  intro x y _ _ hval
  have hxy : x 0 ≠ y 0 := hval
  have hmem : (0 : Fin 1) ∈ Finset.univ.filter (fun i : Fin 1 => x i ≠ y i) := by
    simp [hxy]
  calc (1 : ℝ) = Real.sqrt (allOnes x 0 * allOnes y 0) := by simp [allOnes]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 1 => x i ≠ y i),
          Real.sqrt (allOnes x i * allOnes y i) :=
        Finset.single_le_sum (f := fun i => Real.sqrt (allOnes x i * allOnes y i))
          (fun i _ => Real.sqrt_nonneg _) hmem

/-- The all-one scheme is feasible for the classical adversary on the one-bit
identity. -/
private theorem allOnes_cAdvFeasible : CAdvFeasible identity₁ allOnes := by
  refine ⟨fun _ _ => by norm_num [allOnes], fun x hx _ => absurd (Set.mem_univ x) hx, ?_⟩
  intro x y _ _ hval
  have hxy : x 0 ≠ y 0 := hval
  have hmem : (0 : Fin 1) ∈ Finset.univ.filter (fun i : Fin 1 => x i ≠ y i) := by
    simp [hxy]
  calc (1 : ℝ) = min (allOnes x 0) (allOnes y 0) := by simp [allOnes]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 1 => x i ≠ y i),
          min (allOnes x i) (allOnes y i) :=
        Finset.single_le_sum (f := fun i => min (allOnes x i) (allOnes y i))
          (fun i _ => le_min (by norm_num [allOnes]) (by norm_num [allOnes])) hmem

/-- A geometric mean of two nonnegative numbers bounded by `M` is at most `M`. -/
private theorem sqrt_mul_le_of_le {a b M : ℝ} (hab : a ≤ M) (hb : 0 ≤ b)
    (hbb : b ≤ M) : Real.sqrt (a * b) ≤ M := by
  have hM : 0 ≤ M := le_trans hb hbb
  calc Real.sqrt (a * b) ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (mul_le_mul hab hbb hb hM)
    _ = M := Real.sqrt_mul_self hM

/-- Every bound in the positive-weight bound set of the one-bit identity is at
least one: the pair of inputs forces a geometric mean of at least one. -/
private theorem one_le_of_advBound {M : ℝ} (hM : M ∈ advBoundSet identity₁) : 1 ≤ M := by
  obtain ⟨q, ⟨hneg, -, hcon⟩, hrows⟩ := hM
  have h := hcon (fun _ => true) (fun _ => false) (Set.mem_univ _) (Set.mem_univ _)
    identity₁_values
  have hfilter : Finset.univ.filter (fun i : Fin 1 => (fun _ => true) i ≠ (fun _ => false) i) =
      Finset.univ := by
    ext i
    simp
  rw [hfilter, Fin.sum_univ_one] at h
  have hx : rowSum q (fun _ => true) = q (fun _ => true) 0 := by simp [rowSum]
  have hy : rowSum q (fun _ => false) = q (fun _ => false) 0 := by simp [rowSum]
  have hx' := hrows (fun _ => true)
  have hy' := hrows (fun _ => false)
  rw [hx] at hx'
  rw [hy] at hy'
  exact le_trans h (sqrt_mul_le_of_le hx' (hneg _ 0) hy')

/-- Every bound in the singleton bound set of the one-bit identity is at least
one: the two inputs differ in exactly one coordinate. -/
private theorem one_le_of_advOneBound {M : ℝ} (hM : M ∈ advOneBoundSet identity₁) : 1 ≤ M := by
  obtain ⟨q, ⟨hneg, -, hcon⟩, hrows⟩ := hM
  have h := hcon (fun _ => true) (fun _ => false) (Set.mem_univ _) (Set.mem_univ _)
    identity₁_values ⟨0, by decide, fun j hj => absurd (Fin.eq_zero j) hj⟩
  have hfilter : Finset.univ.filter (fun i : Fin 1 => (fun _ => true) i ≠ (fun _ => false) i) =
      Finset.univ := by
    ext i
    simp
  rw [hfilter, Fin.sum_univ_one] at h
  have hx : rowSum q (fun _ => true) = q (fun _ => true) 0 := by simp [rowSum]
  have hy : rowSum q (fun _ => false) = q (fun _ => false) 0 := by simp [rowSum]
  have hx' := hrows (fun _ => true)
  have hy' := hrows (fun _ => false)
  rw [hx] at hx'
  rw [hy] at hy'
  exact le_trans h (sqrt_mul_le_of_le hx' (hneg _ 0) hy')

/-- On the one-bit identity the singleton adversary is at least one. -/
private theorem one_le_singleton : 1 ≤ singletonAdversaryValue identity₁ := by
  rw [singletonAdversaryValue_eq]
  have hmem : (1 : ℝ) ∈ advOneBoundSet identity₁ :=
    ⟨allOnes, advFeasible_to_advOneFeasible allOnes_advFeasible,
      fun _ => le_of_eq (allOnes_rowSum _)⟩
  exact le_csInf ⟨1, hmem⟩ (fun M hM => one_le_of_advOneBound hM)

/-- On the one-bit identity the classical adversary is at most one. -/
private theorem cAdv_le_one : classicalAdversaryValue identity₁ ≤ 1 := by
  rw [classicalAdversaryValue_eq]
  have hmem : (1 : ℝ) ∈ cAdvBoundSet identity₁ :=
    ⟨allOnes, allOnes_cAdvFeasible, fun _ => le_of_eq (allOnes_rowSum _)⟩
  exact csInf_le (cAdvBoundSet_bddBelow identity₁) hmem

/-- The positive-weight adversary of the one-bit identity is one. -/
example : adversaryValue identity₁ = 1 := by
  obtain ⟨hAdvCAdv, -⟩ := theorem9_adversary_quadratic identity₁
  exact le_antisymm (le_trans hAdvCAdv cAdv_le_one)
    (le_trans one_le_singleton (advOne_le_adv identity₁))

/-- The classical adversary of the one-bit identity is one. -/
example : classicalAdversaryValue identity₁ = 1 :=
  le_antisymm cAdv_le_one
    (le_trans (le_trans one_le_singleton (advOne_le_adv identity₁)) (adv_le_cAdv identity₁))

/-- The singleton adversary of the one-bit identity is one. -/
example : singletonAdversaryValue identity₁ = 1 := by
  obtain ⟨hAdvCAdv, -⟩ := theorem9_adversary_quadratic identity₁
  exact le_antisymm (le_trans (advOne_le_adv identity₁) (le_trans hAdvCAdv cAdv_le_one))
    one_le_singleton
