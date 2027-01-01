/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Combined
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact circular correlations needed by the two gates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset

variable {n k j : ℕ}



/-- The two unit impulses with a selectable sign on the second half. -/
def impulse (s : ℝ) (i : Z) : ℝ := (if i = 0 then 1 else 0) + (if i = 6 then s else 0)

/-- Numerators of the antiperiodic correlation, in units of a third. -/
def slope : Z → ℤ := ![6,4,2,0,-2,-4,-6,-4,-2,0,2,4]

theorem front_shape (v : Vec) (hv : Valid v) (k : Fin 6) :
    corr (plus v) (plus v) (front k) = 2 * impulse 1 (front k) ∧
    corr (minus v) (minus v) (front k) = (slope (front k):ℝ)/3 := by
  by_cases hk : k.val = 0
  · have h := zero_shift v hv
    rw [show k = 0 from Fin.ext hk, show front 0 = 0 from rfl, h.1, h.2]
    norm_num [impulse, slope]
  have hc : ∀ i : Fin 6, ∀ hi : i.val ≠ 0, target ⟨6-i.val, by omega⟩ = -target i ∧
      slope (front i) = 2*target i ∧ front i ≠ 0 ∧ front i ≠ 6 := by decide +kernel
  obtain ⟨ha, hb, h0, h6⟩ := hc k hk
  have h₁ := combined v k
  have h₂ := reflected v k hk
  rw [hv] at h₁
  rw [hv, ha] at h₂
  rw [hb, impulse, ite_eq_right h0, ite_eq_right h6]
  push_cast at h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem second_half (i : Z) :
    impulse 1 (i+6) = impulse 1 i ∧ slope (i+6) = -slope i := by
  have he : ∀ t : Z, ((t+6 = 0) ↔ t = 6) ∧ ((t+6 = 6) ↔ t = 0) ∧
      slope (t+6) = -slope t := by decide +kernel
  obtain ⟨h₁,h₂,h₃⟩ := he i
  exact ⟨by simp only [impulse, h₁, h₂, add_comm], h₃⟩

theorem shape (v : Vec) (hv : Valid v) (t : Z) :
    corr (plus v) (plus v) t = 2 * impulse 1 t ∧
    corr (minus v) (minus v) t = (slope t:ℝ)/3 := by
  have hc : ∀ i : Z, i = front (fold i) ∨ i = front (fold i) + 6 := by decide +kernel
  have ⟨h₁,h₂⟩ := front_shape v hv (fold t)
  rcases hc t with h|h
  · rw [h]
    exact ⟨h₁,h₂⟩
  · obtain ⟨ha,hb⟩ := second_half (front (fold t))
    rw [h, ha, hb, offset_half _ _ 1 (fun i => by rw [plus_half, one_mul]),
      offset_half _ _ (-1) (fun i => by rw [minus_half, neg_one_mul]), h₁,h₂]
    simp [neg_div]

theorem delta_shape (v : Vec) (hv : Valid v) (t : Z) :
    corr (diff (minus v)) (diff (minus v)) t = 4/3 * impulse (-1) t := by
  have hi : ∀ i : Z, 2*slope i - slope (i-1) - slope (i+1) =
      4*((if i = 0 then 1 else 0) + (if i = 6 then (-1:ℤ) else 0)) := by decide +kernel
  have he := congrArg (fun a : ℤ => (a:ℝ)) (hi t)
  push_cast at he
  rw [diff_both, (shape v hv t).2, (shape v hv (t-1)).2, (shape v hv (t+1)).2, impulse]
  linarith only [he]

end Qatlib.Papers.OrderedInsert99.MainResults.Six
