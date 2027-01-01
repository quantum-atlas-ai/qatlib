/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Tent
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Upper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm control of every physical vector after localization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- The finite field conditions used for projecting low-energy vectors. -/
structure Safe (n : ℕ) (s β : ℝ) : Prop where
  /-- The distinguished bit has a positive transverse coupling. -/
  inside : s ∈ Set.Ioo (0:ℝ) 1
  /-- The shifted potential controls the second moment. -/
  confining : ∀ i, i ≤ n → point n i^2+1 ≤ weight n s β i

/-- The finite conditions follow from the field window. -/
theorem Window.safe (w : Window U S α β) : ∀ᶠ n in U, Safe n (S n) β :=
  (w.inside.and w.coercive).mono fun _ h => ⟨h.1,h.2⟩

/-- The bare shifted diagonal dominates the local norm. -/
theorem Safe.one (hs : Safe n s β) (hi : i ≤ n) : 1 ≤ weight n s β i :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (hs.confining i hi)

/-- The layer energy controls the full shifted potential. -/
theorem Safe.diagonal (hs : Safe n s β) (i : ℕ) (v : ℝ × ℝ) :
    weight n s β i*mass₂ v ≤ layer n s β i v :=
  le_add_of_nonneg_right (mul_nonneg (penalty_pos hs.inside.2 n i).le (sq_nonneg _))

/-- The scaled energy dominates the original mass on all physical vectors. -/
theorem Safe.majorizes (hs : Safe n s β) (F : ℕ → ℝ × ℝ) :
    total n F ≤ form n s β F := by
  rw [form]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (sum_nonneg fun i _ => ?_)
  · exact (le_mul_of_one_le_left (mass₂_nonneg _) (hs.one (Nat.le_of_lt_succ
      (mem_range.mp hi)))).trans (hs.diagonal _ _)
  exact mul_nonneg (div_nonneg (tension_nonneg hs.inside.2.le _ _) (sq_nonneg _)) (mass₂_nonneg _)

/-- Cutoff and spin projection both contract the squared norm. -/
theorem project_contract (he : 0 ≤ ε) (n i : ℕ) (s : ℝ) (F : ℕ → ℝ × ℝ) :
    project n s ε F i^2 ≤ mass₂ (F i) := by
  obtain ⟨hh,ht⟩ := tent_unit he (point n i)
  rw [project,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh ht)).trans (direction_contract _ _)

/-- Pointwise loss of projected mass controlled by the physical energy. -/
theorem Safe.pointwise (hs : Safe n s β) (hi : i ≤ n) (he : 0 ≤ ε)
    (hp : core n^4/(1-s) ≤ ε) (F : ℕ → ℝ × ℝ) :
    mass₂ (F i)-project n s ε F i^2 ≤ ε*layer n s β i (F i) := by
  have hr := (root_loss hs.inside.2 n i (F i)).trans (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (penalty_pos hs.inside.2 n i).le (sq_nonneg _)))
  have hl := (tent_loss he (point n i)).trans (mul_le_mul_of_nonneg_left (hs.confining i hi) he)
  have hu := mul_le_mul hl (direction_contract (axisRatio n s i) (F i))
    (sq_nonneg _) (mul_nonneg he (zero_le_one.trans (hs.one hi)))
  rw [project,mul_pow,layer]
  unfold ray at *
  linarith only [hr,hu]

/-- Total projection loss is at most ε times the scaled energy. -/
theorem Safe.mass (hs : Safe n s β) (he : 0 ≤ ε) (hp : core n^4/(1-s) ≤ ε)
    (F : ℕ → ℝ × ℝ) :
    total n F-mass₁ n (project n s ε F) ≤ ε*form n s β F := by
  rw [total,mass₁,← sum_sub_distrib,form,mul_add,mul_sum]
  apply le_add_of_le_of_nonneg (sum_le_sum fun i hi =>
    hs.pointwise (Nat.le_of_lt_succ (mem_range.mp hi)) he hp F)
  exact mul_nonneg he (sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (tension_nonneg hs.inside.2.le _ _) (sq_nonneg _)) (mass₂_nonneg _))

/-- The inverse penalty required in the mass estimate tends to zero. -/
theorem Window.root_error (w : Window U S α β) :
    Tendsto (fun n => core n^4/(1-S n)) U (𝓝 0) := by
  simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),zero_div] using!
    ((core_zero w.large).pow 4).div ((tendsto_const_nhds (x := (1:ℝ))).sub w.time)
      (sub_pos.mpr split_in.2).ne'

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
