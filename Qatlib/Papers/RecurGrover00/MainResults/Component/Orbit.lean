/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Component.Parts

@[expose] public section

/-!
# Each physical amplitude and all the exceptional coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Component

open Qatlib.Foundations.PureStateMath
open Word Finset

variable {M L : Type} [Fintype M] [Fintype L]

variable (β γ : ℝ) (η a : QState (StateIndex M L))

/-- The two affine updates hold at every iteration of the measured word. -/
theorem next (t : ℕ) :
    let v := orbit β γ η a t
    good (orbit β γ η a (t+1)) = advance (good η) (good v) (drive β γ η v) (phase γ) ∧
    bad (orbit β γ η a (t+1)) = advance (bad η) (bad v) (drive β γ η v) 1 := by
  simp only [orbit, Function.iterate_succ_apply']
  apply components

/-- Exact marked evolution for (3.46), written without entrywise division. -/
theorem marked_evolution (t : ℕ) (i : M) :
    let v := orbit β γ η a t
    good v i = good η i * mean (good η) (good v) +
      (-phase γ)^t * residual (good η) (good a) i :=
  individual (good η) (good a) (fun j => good (orbit β γ η a j))
    (fun j => drive β γ η (orbit β γ η a j)) (phase γ) rfl
    (fun j => (next β γ η a j).1) t i

/-- Exact unmarked evolution for (3.47), including zero individual entries. -/
theorem unmarked_evolution (t : ℕ) (i : L) :
    let v := orbit β γ η a t
    bad v i = bad η i * mean (bad η) (bad v) +
      (-1)^t * residual (bad η) (bad a) i :=
  individual (bad η) (bad a) (fun j => bad (orbit β γ η a j))
    (fun j => drive β γ η (orbit β γ η a j)) 1 rfl
    (fun j => (next β γ η a j).2) t i

/-- The paragraph after Eq. (3.4) follows even if an entire sector has
zero reference weight. The probability of each such address is constant. -/
theorem dark (t : ℕ) (i : StateIndex M L) (h : η i = 0) :
    BornProb (orbit β γ η a t) i = BornProb a i := by
  cases i with
  | inl i =>
    have he := marked_evolution β γ η a t i
    simp only [residual,good,h,zero_mul,zero_add,sub_zero] at he
    rw [BornProb, he, norm_mul, norm_pow, norm_neg, phase_norm, one_pow, one_mul]
    rfl
  | inr i =>
    have he := unmarked_evolution β γ η a t i
    simp only [residual,bad,h,zero_mul,zero_add,sub_zero] at he
    rw [BornProb,he,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    rfl

end Qatlib.Papers.RecurGrover00.MainResults.Component
