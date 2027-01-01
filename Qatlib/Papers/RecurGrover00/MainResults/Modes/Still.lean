/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Roots

@[expose] public section

/-!
# Decoupled evolution when the reference phase is trivial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Qatlib.Foundations.PureStateMath
open Component Word
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- The two sectors evolve independently when the diffusion phase is one.
No frequency or eigenvector convention is needed for this case. -/
theorem diagonal {β : ℝ} (h : phase β = 1) (γ : ℝ)
    (η a : QState (StateIndex M L)) (t : ℕ) :
    let v := orbit β γ η a t
    (∀ i, good v i = (-phase γ)^t * good a i) ∧
    (∀ i, bad v i = (-1)^t * bad a i) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    obtain ⟨x,y⟩ := Component.next β γ η a t
    dsimp only
    rw [x,y]
    constructor
    · intro i
      simp only [advance,drive,h,sub_self,zero_mul,mul_zero,zero_sub,ih.1,pow_succ']
      ring
    · intro i
      simp only [advance,drive,h,sub_self,zero_mul,mul_zero,zero_sub,ih.2,pow_succ']
      ring

/-- The nonmixing case has constant probability even for a repeated root. -/
theorem no_mixing {β : ℝ} (h : phase β = 1) (γ : ℝ)
    (η a : QState (StateIndex M L)) (t : ℕ) :
    success β γ η a t = mass (good a) := by
  rw [success,marked]
  simp only [mass,(diagonal h γ η a t).1,norm_mul,norm_pow,norm_neg,phase_norm,
    one_pow,one_mul]

/-- A repeated eigenvalue on positive sector weights forces the diagonal
case, including the endpoints omitted by the strict-frequency formula. -/
theorem repeated_root {β γ : ℝ} (η a : QState (StateIndex M L))
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1)
    (h : phase (minus β γ (mass (good η))) = phase (plus β γ (mass (good η)))) (t : ℕ) :
    success β γ η a t = mass (good a) :=
  no_mixing (by
    by_contra hn
    exact distinct γ hw hu hn (sub_eq_zero.mpr h)) γ η a t

end Qatlib.Papers.RecurGrover00.MainResults.Modes
