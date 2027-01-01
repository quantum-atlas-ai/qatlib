/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Example

@[expose] public section

/-!
# Exact integer maximum versus the real maximum of the source profile
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Schedule

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
variable {β w : ℝ}
open Match

/-- One and the same physical instance has a real peak of one, integer
maximum three quarters, and no integer pair half a probability period apart. -/
theorem obstruction :
    let η := Example.reference (1/4)
    let p := generalizedSuccess pi pi η outside
    let d := ω pi pi (mass (good η))
    Normalized η ∧ Normalized outside ∧
      d = pi/3 ∧ (∀ n, p n = sin (d*n)^2) ∧
      sin (d*(3/2))^2 = 1 ∧ p 1 = 3/4 ∧ (∀ n, p n ≤ 3/4) ∧
      (¬ ∃ i j : ℕ, (j:ℝ) - i = pi/(2*d)) := by
  intro η p d
  have he : d = pi/3 := by unfold d η;rw [Example.weight (by norm_num),frequency]
  have hp (n : ℕ) : p n = sin (d*n)^2 := by
    unfold p d η
    rw [unmarked (by norm_num) (by norm_num),Example.weight (by norm_num)]
  refine ⟨Example.normalized_ref (by norm_num) (by norm_num),outside_normalized,he,hp,
    ?_,?_,?_,?_⟩
  · rw [he,show pi/3*(3/2) = pi/2 by ring,Real.sin_pi_div_two,one_pow]
  · rw [hp,he,Nat.cast_one,mul_one]
    have h := Real.sin_sq_add_cos_sq (pi/3)
    rw [Real.cos_pi_div_three] at h
    linarith
  · intro n
    rw [hp,he]
    exact missed n
  · rintro ⟨i,j,h⟩
    rw [he,show pi/(2*(pi/3)) = (3:ℝ)/2 by field_simp] at h
    have hu : (2:ℝ)*j = 2*i+3 := by linarith
    have hn : 2*j = 2*i+3 := by exact_mod_cast hu
    omega

/-- The unknown-phase strategy cannot promise anything for a zero peak.
A legal input with no projection on either reference component can remain
unmarked forever. -/
theorem dark_input (β γ : ℝ) (n : ℕ) :
    generalizedSuccess β γ (Example.reference 1) outside n = 0 := by
  rw [readout,zero_unmarked β γ _ _ (Example.normalized_ref (by norm_num) le_rfl)
    outside_normalized (by simp [mass,bad,Example.reference])]
  simp [mass,good,outside]

end Qatlib.Papers.RecurGrover00.MainResults.Schedule
