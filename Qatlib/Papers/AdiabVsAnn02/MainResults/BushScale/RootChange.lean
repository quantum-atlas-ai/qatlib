/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.RootLoss
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local comparison of physical and scaled amplitudes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- The root ratio in either direction is bounded by the same local loss. -/
theorem root_step (h : Band n s X) (hi : i ≤ n) (a b : Fin 2) :
    X a i ≤ rootLoss n i s*X b i := by
  have hp := (h.pos b i).le
  have hs := h.path.time
  have ht : a = b ∨ a = b.rev := by fin_cases a <;> fin_cases b <;> decide
  rcases ht with rfl|rfl
  · exact le_mul_of_one_le_left hp (rootLoss_one hi hs.2)
  have he : 0 ≤ energy n s X := energy_nonneg zero_le_one (Set.Ico_subset_Icc_self hs) _
  have hd : 0 ≤ drive s := (half_pos (sub_pos.mpr hs.2)).le
  have hl := mul_nonneg (show 0 ≤ prevEdge n i from sqrt_nonneg _) (h.pos b (i-1)).le
  have hr := mul_nonneg (show 0 ≤ edge n i from sqrt_nonneg _) (h.pos b (i+1)).le
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.path.root)
  linarith only [h.row hi b,mul_nonneg hd (add_nonneg hl hr),
    mul_le_mul_of_nonneg_right (toll_bound hi hs b) hp,mul_nonneg he hp]

/-- The ratio of the two entries of the ground reference satisfies
the same bound as the true mode. -/
theorem axis_step (h : Regular n s) (hi : i ≤ n) (a b : Fin 2) :
    axis n i s a ≤ rootLoss n i s*axis n i s b := by
  have hs := h.time
  have hp := (axis_pos n i hs.2 b).le
  have ht : a = b ∨ a = b.rev := by fin_cases a <;> fin_cases b <;> decide
  rcases ht with rfl|rfl
  · exact le_mul_of_one_le_left hp (rootLoss_one hi hs.2)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.root)
  linarith only [block_action n i hs.2 b,mul_nonneg (block_nonneg hi hs) hp,
    mul_le_mul_of_nonneg_right (toll_bound hi hs b) hp]

/-- Any physical amplitude at this layer can be compared to any transformed one. -/
theorem physical_step (h : Band n s X) (hi : i ≤ n) (a b : Fin 2) :
    X a i ≤ rootLoss n i s^2*Critical.amplitude n s X b i := by
  have ht := axis_step h.path hi b 1
  rw [show axis n i s 1 = 1 by simp [axis],mul_one] at ht
  have he := mul_le_mul_of_nonneg_right ht (h.positive b i).le
  rw [recover _ _ h.path.time.2] at he
  rw [sq,mul_assoc]
  exact (root_step h hi a b).trans
    (mul_le_mul_of_nonneg_left he (zero_le_one.trans (rootLoss_one hi h.path.time.2)))

/-- Bounded forward comparison to every physical weight up to the pin
if the interval extended to twice its length is controlled. -/
theorem compare_forward (h : Band n s X) (hij : i ≤ j) (hk : beyond i j ≤ n)
    (hm : 0 < m) (hM : M+M*m < chooseTwo m)
    (hc : ∀ b p, i < p → p < beyond i j →
      Controlled n s X b p ((beyond i j:ℝ)-i) M) (c : Fin 2) :
    ∀ l, i ≤ l → l ≤ j → X c i ≤ (rootLoss n i s^2*2^m)*X 1 l := by
  obtain ⟨b,hb⟩ := reach h hij hk hm hM hc
  intro l hl hr
  have hi : i ≤ n := by unfold beyond at hk;omega
  rw [mul_assoc]
  exact (physical_step h hi c b).trans (mul_le_mul_of_nonneg_left (hb l hl hr) (sq_nonneg _))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
