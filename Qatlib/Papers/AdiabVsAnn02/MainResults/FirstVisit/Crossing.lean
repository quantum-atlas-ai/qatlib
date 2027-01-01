/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Arrival
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.NewHits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# All first visits under a single tracking requirement

Section 3 allows a prescribed temperature sequence which skips temperature
one. At the first proposal crossing this threshold we use its actual bath,
including a jump to zero. No equilibrium assumption is needed elsewhere.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- At the first proposal of temperature at most one, the actual
post-proposal law is within δ of the Gibbs law of that bath. -/
def Near (l : List (Trial n)) (δ : ℝ) : Prop :=
  ∀ a c r, l = a ++ c :: r → (∀ d ∈ a, Real.exp (-1) < d.bath.rate) →
    c.bath.rate ≤ Real.exp (-1) → error c.bath.rate (checkpoint (a ++ [c])) ≤ δ

/-- Tracking at every prescribed temperature implies the one error
condition used in the visit estimate. -/
theorem near_of_tracking (l : List (Trial n)) {δ : ℝ}
    (ht : ∀ a c r, l = a ++ c :: r → error c.bath.rate (checkpoint (a ++ [c])) ≤ δ) :
    Near l δ := fun a c r h _ _ => ht a c r h

/-- A finite temperature sequence has a first crossing unless it
stays strictly above the unit temperature throughout. -/
theorem first_cold (l : List (Trial n)) :
    (∀ c ∈ l, Real.exp (-1) < c.bath.rate) ∨
    ∃ a c r, l = a ++ c :: r ∧ (∀ d ∈ a, Real.exp (-1) < d.bath.rate) ∧
      c.bath.rate ≤ Real.exp (-1) := by
  induction l with
  | nil => exact Or.inl (by simp)
  | cons c l ih =>
    rcases le_or_gt c.bath.rate (Real.exp (-1)) with h|h
    · exact Or.inr ⟨[],c,l,rfl,by simp,h⟩
    rcases ih with hu|⟨a,d,r,he,ha,hd⟩
    · exact Or.inl (List.forall_mem_cons.mpr ⟨h,hu⟩)
    · exact Or.inr ⟨c::a,d,r,by rw [he,List.cons_append],List.forall_mem_cons.mpr ⟨h,ha⟩,hd⟩

/-- The contribution of both portions of the schedule under a
common deterministic bound t on the number of proposals. -/
def cost (n t : ℕ) := 7 * (t+1:ℝ)^2 * (9999/10000:ℝ)^n

/-- The common estimate absorbs the pre-crossing reserve and the
post-crossing visit contributions. -/
theorem combine (n : ℕ) {u v t : ℕ} (hu : u ≤ t) (hv : v ≤ t) :
    warmCost n u + (3*v+2:ℝ)*(9/10:ℝ)^n ≤ cost n t := by
  have h₁ : (u:ℝ) ≤ t := by exact_mod_cast hu
  have h₂ : (v:ℝ) ≤ t := by exact_mod_cast hv
  unfold warmCost budget allowance cost
  calc
    _ ≤ 64/63 * (t+1:ℝ)^2 * (9999/10000:ℝ)^n +
        t * (2*(9999/10000:ℝ)^n) + (3*t+2:ℝ)*(9999/10000:ℝ)^n := by
      have ha : (17/18:ℝ)^n ≤ (9999/10000:ℝ)^n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hb : (9/10:ℝ)^n ≤ (9999/10000:ℝ)^n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul (by gcongr) ha (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_right h₁ (by positivity)
      · exact mul_le_mul (by linarith) hb (by positivity) (by positivity)
    _ = (64/63 * (t+1:ℝ)^2 + 2*t + (3*t+2)) * (9999/10000:ℝ)^n := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) t]

/-- A full visit bound for any prescribed cooling schedule from the
uniform input. The error is charged once, even if many proposals
follow the checkpoint. The event includes the beginning of the run. -/
theorem full_bound (l : List (Trial n)) (hc : Cooling l) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : Near l δ) {t : ℕ} (hl : l.length ≤ t) :
    initial l ≤ cost n t + δ := by
  rcases first_cold l with h|⟨a,c,r,rfl,ha,hu⟩
  · have hb := warm_bound l hc (fun d hd => unit_rate.1.trans (h d hd).le)
    refine hb.trans (le_add_of_le_of_nonneg ?_ hδ)
    exact (le_add_of_nonneg_right (by positivity)).trans (combine n hl (Nat.zero_le t))
  have h₀ := (List.pairwise_append.mp hc).1
  have h₁ := (List.pairwise_cons.mp (List.pairwise_append.mp hc).2.1).1
  have hp := crossing a h₀ (fun d hd => (ha d hd).le) c
  have hj := ht a c r rfl ha hu
  have hb := hu.trans unit_rate.2
  have hq := cold r c.bath.rate_bounds.1 hb (fun d hd => (h₁ d hd).trans hb)
    (checkpoint_total (a ++ [c]))
  rw [List.length_append,List.length_cons] at hl
  have he := combine n (t := t) (u := a.length+1) (v := r.length) (by omega) (by omega)
  have hs := split_bound (a ++ [c]) r
  rw [List.append_assoc,List.singleton_append] at hs
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
