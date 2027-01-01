/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform ground-component ratios for the finite cubic chain

Before the high-cost tail the ground equation and a lower bound
on the field control each ratio. In the tail the reverse estimate
supplies the same inequalities without division by a small field.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Coherent
variable {n q : ℕ} {s : ℝ} {x : Fin (n+1) → ℝ}

private theorem core_bound (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hg : Ground (symH q n s) x) (i : Fin n) (hi : ¬ TailEdge s i) :
    onsite q n i.val s-mean x (symH q n s) ≤ ratioCost q/2*field n s*n := by
  have hf := field_lower hn hs.2
  have hp : 0 ≤ field n s*n := mul_nonneg (hf.1.trans_le hf.2).le (Nat.cast_nonneg _)
  have hu : s*(n:ℝ)^2*i.val ≤ 48*field n s*n := by
    unfold TailEdge at hi
    exact (mul_le_mul_of_nonneg_left (by simp : (i.val:ℝ) ≤ i.val+1)
      (mul_nonneg hs.1 (sq_nonneg _))).trans (le_of_not_ge hi)
  have ht := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (q:ℝ)+2)
  have he := mul_le_mul_of_nonneg_left (cubic_upper q i.isLt.le) hs.1
  have hl := energy_lower hn hq hs hg
  unfold onsite ratioCost
  have hq' := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hp
  unfold field at *
  linarith only [hp,ht,he,hl,hq']

private theorem core_ratio (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hx : ∀ i, 0 < x i) (hg : Ground (symH q n s) x)
    (he : symH q n s *ᵥ x = mean x (symH q n s) • x)
    (i : Fin n) (hi : ¬ TailEdge s i) :
    edge n i.val*x i.succ ≤ ratioCost q*n*x i.castSucc ∧
      x i.succ ≤ 100*ratioCost q*n*hopping n i.val s*x i.castSucc := by
  have hf := field_lower hn hs.2
  have hp := hf.1.trans_le hf.2
  have hh := (forward_row hn hs.2 hx he i).trans
    (mul_le_mul_of_nonneg_right (core_bound hn hq hs hg i hi) (hx i.castSucc).le)
  have ha : edge n i.val*x i.succ ≤ ratioCost q*n*x i.castSucc := by
    apply le_of_mul_le_mul_left _ hp
    change field n s*(1/2*edge n i.val)*x i.succ ≤ _ at hh
    linarith only [hh]
  have hb : 1 ≤ 100*hopping n i.val s := by
    have h₁ := field_before_tail hn hs i hi
    have h₂ := mul_le_mul_of_nonneg_left (edge_range i.isLt).1 hp.le
    change 1 ≤ 100*(field n s*(1/2*edge n i.val))
    linarith only [h₁,h₂]
  have hc : 0 < ratioCost q := zero_lt_one.trans_le (ratioCost_one q)
  have hd := hx i.castSucc
  refine ⟨ha,((le_mul_of_one_le_left (hx i.succ).le (edge_range i.isLt).1).trans ha).trans ?_⟩
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ ratioCost q*n*x i.castSucc)
    hb).trans_eq (by ring)

/-- Forward growth and weighted edge bounds hold on every edge of
the symmetric ground state, uniformly up to the open endpoint. -/
theorem cubic_ratios (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hx : ∀ i, 0 < x i) (hg : Ground (symH q n s) x)
    (he : symH q n s *ᵥ x = mean x (symH q n s) • x) (i : Fin n) :
    edge n i.val*x i.succ ≤ ratioCost q*n*x i.castSucc ∧
      x i.succ ≤ 100*ratioCost q*n*hopping n i.val s*x i.castSucc := by
  by_cases hi : TailEdge s i
  · obtain ⟨ha,hb⟩ := tail_decrease hn hq hs hx hg he i hi
    have hh : (n:ℝ) ≤ ratioCost q*n :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (ratioCost_one q)
    have ht : 49 ≤ 100*ratioCost q*n := by
      linarith only [hh,show (4:ℝ) ≤ n by exact_mod_cast hn]
    have hp := (edge_scale hn hs.2 i.isLt).1
    exact ⟨mul_le_mul ((edge_range i.isLt).2.trans hh) ha (hx _).le
      ((Nat.cast_nonneg n).trans hh),
      hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hp.le) (hx _).le)⟩
  exact core_ratio hn hq hs hx hg he i hi

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
