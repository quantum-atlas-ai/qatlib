/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Collision
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The random merged coefficient in (A.5)

At a private choice only the marked label contributes. At a shared
choice the merged coefficient counts all positive choices in the
block, including the marked label. Its unconditional fluctuation is
the sum of D independent signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Collision

open PredicateFour.CSPModel PredicateFour.CSPFamily
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m D : ℕ}

/-- Labels of the shared block. -/
def block (D m : ℕ) := Finset.univ.filter (fun j : Fin m => j.val < D)

/-- The algebraic excess of positive draws over negative draws in the block. -/
def imbalance (D : ℕ) (ω : Fin m → Bool) : ℝ :=
  ∑ j ∈ block D m, sgn (ω j)

/-- A positive marked draw collides with the positive draws of its block. -/
theorem shared {i : Fin m} (hi : i.val < D) (j : Fin m) (p : Bool) :
    chosen D j p = chosen D i true ↔ j ∈ block D m ∧ p = true := by
  constructor
  · intro h
    have hh : Sum.inl (true,none) ∈ chosen D j p := by
      rw [h]
      simp [chosen,Adaptive.pick,input,key,hi]
    cases p <;> by_cases hj : j.val < D <;>
      simp [chosen,Adaptive.pick,input,key,hj,block] at hh ⊢
  · rintro ⟨hj,rfl⟩
    simp [chosen,Adaptive.pick,input,key,hi,(Finset.mem_filter.mp hj).2]

/-- A negative marked draw uses its private data bit. -/
theorem separate (D : ℕ) (i j : Fin m) (ω : Fin m → Bool) (hi : ω i = false) :
    chosen D j (ω j) = chosen D i (ω i) ↔ j = i := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have hh : Sum.inr i ∈ chosen D j (ω j) := by
    rw [h,hi]
    simp [chosen,Adaptive.pick]
  cases hh' : ω j <;> simp [chosen,Adaptive.pick,input,hh'] at hh
  exact hh.symm

variable (hm : 0 < m)

/-- Actual per-table selected coefficient. -/
def selected (D : ℕ) (i : Fin m) (ω : Fin m → Bool) :=
  Walsh.coeff ((family D hm).pred i (ω i)).val (chosen D i (ω i))

/-- Merging the selected coefficients at a marked support. -/
def merged (D : ℕ) (i : Fin m) (ω : Fin m → Bool) :=
  ∑ j, if chosen D j (ω j) = chosen D i (ω i) then selected hm D j ω else 0

/-- The marked coefficient is deterministic after tie breaking. -/
theorem value (D : ℕ) (i : Fin m) (ω : Fin m → Bool) :
    selected hm D i ω = 1/4 := (maximal hm D i (ω i)).2.2.2.2.1

/-- Its variance in the numerator of (A.7) is zero. -/
theorem variance (D : ℕ) (i : Fin m) :
    (family D hm).instanceLaw.variance (selected hm D i) = 0 := by
  let L : FinDist (Fin m → Bool) := (family D hm).instanceLaw
  change L.variance (selected hm D i) = 0
  rw [FinDist.variance,funext (value hm D i),Greedy.Avg.constant]
  norm_num [Greedy.Avg.constant]

/-- No other table can contribute to a private support. -/
theorem private_value (D : ℕ) (i : Fin m) (ω : Fin m → Bool) (hi : ω i = false) :
    merged hm D i ω = 1/4 := by
  simp only [merged,separate D i _ ω hi,Finset.sum_ite_eq',Finset.mem_univ,ite_true,value]

/-- The coefficient at the common support equals one quarter of
the number of positive choices in the block. -/
theorem shared_value (hd : D ≤ m) {i : Fin m} (hi : i.val < D)
    (ω : Fin m → Bool) (hp : ω i = true) :
    merged hm D i ω = ((D:ℝ) + imbalance D ω)/8 := by
  have he (j : Fin m) :
      (if chosen D j (ω j) = chosen D i (ω i) then selected hm D j ω else 0) =
        if j ∈ block D m then (1 + sgn (ω j))/8 else 0 := by
    simp only [hp,shared hi,value]
    by_cases hj : j ∈ block D m <;> cases ω j <;> norm_num [hj]
  have hc : (block D m).card = D := by rw [block,Fin.card_filter_val_lt,min_eq_right hd]
  simp only [merged,he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,hc,nsmul_eq_mul,mul_one,imbalance]

/-- Exactly D is the second moment of the sign excess, without
conditioning on the marked bit. -/
theorem moment (hd : D ≤ m) :
    (family D hm).instanceLaw.expect (fun ω => imbalance D ω ^ 2) = D := by
  have he := Greedy.second (fun _ : Fin m => uniformBool) (fun _ => sgn)
    (fun _ => uniformBool_expect_sgn) (block D m)
  have hs : uniformBool.expect (fun p => sgn p ^ 2) = 1 := by norm_num [uniformBool_expect]
  exact he.trans (by simp [hs,block,Fin.card_filter_val_lt,min_eq_right hd])

end Qatlib.Papers.QAOACSP16.MainResults.Collision
