/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Ordinary.Orbit

@[expose] public section

/-!
# A disjoint pair of optimal integer times with the same ordinary statistics
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Ordinary

open Word Modes Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)

/-- First measured law. -/
def p (n : ℕ) := generalizedSuccess pi pi η a n

/-- Second measured law. -/
def q (n : ℕ) := generalizedSuccess pi pi η b n

/-- The two input states merely permute unmarked entries, but the
first three measured success probabilities are ordered differently. -/
theorem samples :
    p 0 = 1/5 ∧ p 1 = 9/20 ∧ p 2 = 1/20 ∧
    q 0 = 1/5 ∧ q 1 = 1/20 ∧ q 2 = 9/20 := by
  have h (x : ℝ) : ‖(x:ℂ)*c‖^2 = x^2*(1/5) := by
    rw [norm_mul,mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,square]
  have h₀ : ‖(c:ℂ)‖^2 = 1/5 := by simpa using h 1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [p,a,initial,h₀]
  · rw [p,a,advance,step,initial]
    rw [show z c (2*c) 0 0 + c = ((3/2:ℝ):ℂ)*c by unfold z;push_cast;ring,h]
    norm_num
  · rw [p,a,advance,step,advance,step,initial]
    have hh := h (1/2)
    convert hh using 2
    · unfold z
      push_cast
      ring_nf
    · norm_num
  · rw [q,b,initial,h₀]
  · rw [q,b,advance,step,initial]
    rw [show z c 0 (2*c) 0 + c = ((-(1/2):ℝ):ℂ)*c by unfold z;push_cast;ring,h]
    norm_num
  · rw [q,b,advance,step,advance,step,initial]
    have hh := h (-(3/2))
    convert hh using 2
    · unfold z
      push_cast
      ring_nf
    · norm_num

/-- There is no integer time maximizing both laws. In particular the
ordinary means and second moments cannot replace the primed weighted data. -/
theorem incompatible :
    ¬ ∃ t : ℕ, (∀ n, p n ≤ p t) ∧ (∀ n, q n ≤ q t) := by
  obtain ⟨h₀,h₁,h₂,g₀,g₁,g₂⟩ := samples
  have hs (t : ℕ) : p t + q t ≤ 1/2 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < 3
      · interval_cases t <;> linarith
      obtain ⟨k,rfl⟩ : ∃ k, t = k+3 := ⟨t-3,by omega⟩
      exact le_trans (le_of_eq (congrArg₂ (· + ·) (period_three a normalized.2.1 k)
        (period_three b normalized.2.2 k))) (ih k (by omega))
  rintro ⟨t,hp,hq⟩
  linarith [hp 1,hq 2,hs t]

end Qatlib.Papers.RecurGrover00.MainResults.Ordinary
