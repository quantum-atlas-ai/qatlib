/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LayerBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Total success mass of a cooled excursion

Measure a killed excursion relative to the maximum energy of the
band. The density factor grows as the bath cools. Reversibility
makes the weighted mass increase by at most the size of the target
layer per proposal. No local drift sign is needed within the band.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Real Finset
variable {n k v : ℕ} {β : ℝ} {H : ℕ → ℝ} {l : List Bath}

/-- Cooling order on the prescribed baths with a fresh uniform bit
proposal at each step. This includes any frozen final segment. -/
def Cooled (l : List Bath) := l.Pairwise (fun b c => c.rate ≤ b.rate)

/-- The finite target layer has at least the energy of every layer
through the upper entrance, allowing arbitrary oscillations. -/
def Top (H : ℕ → ℝ) (k v : ℕ) : Prop := k ≤ v ∧ ∀ w, k ≤ w → w ≤ v → H w ≤ H k

/-- A purely frozen excursion cannot reach the top energy starting
strictly below it. -/
theorem frozen_support (ht : Top H k v) (hf : ∀ b ∈ l, b.rate ≤ 0)
    (z : Bits n) (hz : lift H z < H k) : visit H k v l z = 0 := by
  induction l generalizing z with
  | nil =>
    have hh : hammingWeight z ≠ k := fun h => hz.ne (congrArg H h)
    simp [visit,excursion,hh]
  | cons b l ih =>
    have hu : b = .frozen := by
      have h₀ := hf b (List.mem_cons_self ..)
      cases b with
      | frozen => rfl
      | finite γ _ => exact False.elim ((exp_pos _).not_ge h₀)
    subst b
    by_cases hh : k ≤ hammingWeight z ∧ hammingWeight z ≤ v
    · have he : hammingWeight z ≠ k := fun h => hz.ne (congrArg H h)
      have hl : k < hammingWeight z ∧ hammingWeight z ≤ v := by omega
      rw [active_step _ _ _ _ hl]
      exact frozen_below (ih (fun c hc => hf c (List.mem_cons_of_mem _ hc))) z hz
    exact outside H _ z ht.1 hh

private theorem mass_step (hn : 0 < n) (ht : Top H k v) (b : Bath)
    (l : List Bath) (W : Bits n → ℝ) (hp : ∀ z, 0 ≤ W z)
    (h : ∀ z : Bits n, k < hammingWeight z → hammingWeight z ≤ v →
      factor β (H k) H z * uniformStep H b (visit H k v l) z ≤
        W z * uniformStep H b (visit H k v l) z) :
    ∑ z, factor β (H k) H z * visit H k v (b::l) (z : Bits n) ≤
      size n k + ∑ z, W z * uniformStep H b (visit H k v l) z := by
  rw [size,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hu := (uniform_bounded hn H b _ (visit_bounds hn H k v l) z).1
  have hv := mul_nonneg (hp z) hu
  by_cases hz : hammingWeight z=k
  · rw [immediate _ _ _ _ _ hz]
    simpa [mark,factor,lift,hz] using hv
  by_cases hh : k ≤ hammingWeight z ∧ hammingWeight z ≤ v
  · have he : k < hammingWeight z ∧ hammingWeight z ≤ v := by omega
    rw [active_step _ _ _ _ he]
    exact (h z he.1 he.2).trans (le_add_of_nonneg_left (mark_bounds _ _).1)
  rw [outside H _ z ht.1 hh,mul_zero]
  exact add_nonneg (mark_bounds k z).1 hv

/-- At an inverse temperature no greater than any in the remaining
schedule, the excursion has weighted total mass at most its number
of possible visit times times the size of the target layer. -/
theorem weighted_excursion (hn : 0 < n) (ht : Top H k v) (hc : Cooled l)
    (hβ : 0 ≤ β) (hβ' : ∀ b ∈ l, b.rate ≤ exp (-β)) :
    ∑ z : Bits n, factor β (H k) H z * visit H k v l z ≤ (l.length+1:ℝ)*size n k := by
  induction l generalizing β with
  | nil =>
    have he (z : Bits n) : factor β (H k) H z*visit H k v [] z = mark k z := by
      by_cases h : hammingWeight z=k <;> simp [visit,excursion,mark,factor,lift,h]
    simp only [he,size,List.length_nil,Nat.cast_zero,zero_add,one_mul,le_refl]
  | cons b l ih =>
    obtain ⟨hh,hl⟩ := List.pairwise_cons.mp hc
    have hx := hβ' b (List.mem_cons_self ..)
    have hd : ((b::l).length+1:ℝ)*size n k =
        size n k+(l.length+1:ℝ)*size n k := by rw [List.length_cons,Nat.cast_succ]; ring
    rw [hd]
    cases b with
    | finite γ hγ =>
      have hle : β ≤ γ := neg_le_neg_iff.mp (exp_le_exp.mp hx)
      have hp (z : Bits n) : 0 ≤ factor γ (H k) H z := (exp_pos _).le
      apply (mass_step hn ht (.finite γ hγ) l _ hp ?_).trans
      · exact add_le_add le_rfl ((finite_mass hn hγ _ _ _).trans (ih hl hγ hh))
      · intro z hz hu
        have hw : 0 ≤ H k-lift H z := sub_nonneg.mpr (ht.2 _ hz.le hu)
        exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle hw))
          (uniform_bounded hn H _ _ (visit_bounds hn H k v l) z).1
    | frozen =>
      have h₀ : ∀ z : Bits n, lift H z < H k → visit H k v l z = 0 := frozen_support ht hh
      have hp (z : Bits n) : 0 ≤ atLevel (H k) H z := by unfold atLevel; split <;> simp
      apply (mass_step hn ht .frozen l _ hp ?_).trans
      · apply add_le_add le_rfl
        have he := ih hl (β := 0) le_rfl (fun c _ => by simpa using (Bath.rate_bounds c).2)
        simp only [factor,zero_mul,exp_zero,one_mul] at he
        exact (frozen_mass hn h₀ (fun z => (visit_bounds hn H k v l z).1)).trans he
      · intro z hz hu
        have hw : lift H z ≤ H k := ht.2 _ hz.le hu
        rcases hw.eq_or_lt with h|h
        · simp [factor,atLevel,h]
        · rw [frozen_below h₀ z h,mul_zero,mul_zero]

/-- At the initial infinite-temperature weighting all strings carry
the same mass. -/
theorem excursion_mass (hn : 0 < n) (ht : Top H k v) (hc : Cooled l) :
    ∑ z : Bits n, visit H k v l z ≤ (l.length+1:ℝ)*size n k := by
  simpa [factor] using weighted_excursion hn ht hc (β := 0) le_rfl
    (fun b _ => by simpa using (Bath.rate_bounds b).2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
