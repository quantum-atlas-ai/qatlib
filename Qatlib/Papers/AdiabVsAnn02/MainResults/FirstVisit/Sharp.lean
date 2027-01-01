/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Untracked
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushQuench
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Sharpness and the distinction between reaching and tracking

The high-probability requirement of Section 3 fails for every prescribed
polynomial schedule. Without tracking one can still attain a nonvanishing
single-run probability. The sharp limiting supremum is one half, even when
every proposal must use a finite inverse temperature.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open Filter
open scoped Topology

/-- Success probabilities of one cooling run with the prescribed cap
and admissible baths, starting uniformly over all n+1 bits. -/
def outcomes (allowed : Bath → Prop) (n t : ℕ) :=
  {q : ℝ | ∃ l : List (Trial n), Cooling l ∧ l.length ≤ t ∧
    (∀ c ∈ l, allowed c.bath) ∧ q = initial l}

/-- An empty schedule is always an admissible choice. -/
theorem outcomes_nonempty (allowed : Bath → Prop) (n t : ℕ) :
    (outcomes allowed n t).Nonempty :=
  ⟨_,[],by simp [Cooling],Nat.zero_le t,by simp,rfl⟩

/-- The set includes only actual visit probabilities, each at most one. -/
theorem outcomes_bounded (allowed : Bath → Prop) (n t : ℕ) :
    BddAbove (outcomes allowed n t) := by
  refine ⟨1,?_⟩
  rintro q ⟨l,_,_,_,rfl⟩
  rw [initial_eq]
  exact (sum_le_sum (s := univ) fun z _ => mul_le_of_le_one_right (start_nonneg z)
    (success_bounds l z.1 z.2).2).trans_eq (start_total n)

private theorem approach :
    Tendsto (fun n : ℕ => 1/2 - 1/(4*(n:ℝ))) atTop (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x := (1/2:ℝ))).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/4:ℝ))
  rw [mul_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [one_div,mul_inv]

/-- A finite-temperature sweep of the leaves gives the lower bound
with n proposals. The admissible baths may exclude the frozen endpoint. -/
theorem sweep_attains {allowed : Bath → Prop} (ha : ∀ β hβ, allowed (.finite β hβ))
    (hn : 0 < n) {t : ℕ} (ht : n ≤ t) :
    1/2 - 1/(4*(n:ℝ)) ≤ sSup (outcomes allowed n t) := by
  obtain ⟨β,hβ,hl,hc,hq⟩ := quench hn
  refine hq.trans (le_csSup (outcomes_bounded _ _ _) ⟨_,hc,hl.le.trans ht,?_,rfl⟩)
  intro c hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact ha β hβ

/-- The limiting optimum among single prescribed runs is exactly
one half for any polynomial cap that eventually permits n proposals. -/
theorem sharp {allowed : Bath → Prop} (ha : ∀ β hβ, allowed (.finite β hβ))
    (t : ℕ → ℕ) (A k : ℕ) (hl : ∀ᶠ n in atTop, n ≤ t n)
    (ht : ∀ᶠ n in atTop, t n ≤ A*n^k) :
    Tendsto (fun n => sSup (outcomes allowed n (t n))) atTop (𝓝 (1/2)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    filter_upwards [eventually_gt_atTop 0,hl,approach.eventually (lt_mem_nhds hx)] with n hn h hq
    exact lt_of_lt_of_le hq (sweep_attains ha hn h)
  · intro x hx
    filter_upwards [ht,half_upper A k (half_pos (sub_pos.mpr hx))] with n hn hu
    refine lt_of_le_of_lt (csSup_le (outcomes_nonempty _ _ _)
      (a := 1/2 + (x - 1/2)/2) ?_) (by linarith)
    rintro q ⟨l,hc,hm,_,rfl⟩
    exact (hu l hc (hm.trans hn)).le

/-- A finite-temperature quench attains the limiting constant only
by violating the small tracking error premise at the crossing. -/
theorem quench_outside {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∃ β : ℝ, ∃ hβ : 0 ≤ β,
      let l := sweep n (.finite β hβ)
      l.length = n ∧ Cooling l ∧ 1/2 - 1/(4*(n:ℝ)) ≤ initial l ∧ ¬Near l δ := by
  have he := approach.sub (polynomial_cost 1 1)
  simp only [sub_zero,one_mul,pow_one] at he
  filter_upwards [eventually_gt_atTop 0,he.eventually (lt_mem_nhds hu)] with n hn h
  obtain ⟨β,hβ,hl,hc,hq⟩ := quench hn
  refine ⟨β,hβ,hl,hc,hq,?_⟩
  intro ht
  have hb := full_bound _ hc hδ ht hl.le
  change δ < 1/2 - 1/(4*(n:ℝ)) - cost n n at h
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
