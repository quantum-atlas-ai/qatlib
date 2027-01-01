/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionFlow

@[expose] public section

/-!
# Error propagation through one ordered pass

The product of two first-order approximations has a mixed contribution.
Recording it explicitly avoids summing the step remainders as if a pass
were a sum. The growth exponent also covers noncontractive truncations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D : ℕ}

/-- A step `f` with first-order change `L`. The three nonnegative numbers bound
the change, the residual and the logarithmic growth of the trace norm. -/
def Fits (f L : Operator D → Operator D) (a b r : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ r ∧
  (∀ X Y, L (X - Y) = L X - L Y) ∧
  (∀ X, (L X).traceNorm ≤ a * X.traceNorm) ∧
  (∀ X, (f X).traceNorm ≤ Real.exp r * X.traceNorm) ∧
  (∀ X, (f X - (X + L X)).traceNorm ≤ Real.exp r * b * X.traceNorm)

theorem exp_mono {x y : ℝ} (hx : 0 ≤ x) : Real.exp y ≤ Real.exp (x + y) :=
  Real.exp_le_exp.mpr (by linarith)

theorem step_move {f L : Operator D → Operator D} {a b r : ℝ}
    (h : Fits f L a b r) (X : Operator D) :
    (f X - X).traceNorm ≤ Real.exp r * (a + b) * X.traceNorm := by
  obtain ⟨ha,_,hr,_,hl,_,he⟩ := h
  rw [show f X - X = L X + (f X - (X + L X)) by abel]
  refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add (hl X) (he X)).trans ?_)
  have hx := mul_nonneg ha (Matrix.traceNorm_nonneg X)
  linarith [mul_le_mul_of_nonneg_right (Real.one_le_exp hr) hx]

private theorem compose_scalar {x y a b r c d s : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.exp r * x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    Real.exp s * d * y + c * (Real.exp r * (a+b) * x) + Real.exp r * b * x ≤
      Real.exp (r+s) * (b+d+c*(a+b)) * x := by
  have h : Real.exp r ≤ Real.exp (r + s) := by rw [add_comm]; exact exp_mono hs
  have h₁ := mul_le_mul_of_nonneg_left hy (show 0 ≤ Real.exp s * d by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ c * (a+b) * x by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h (show 0 ≤ b * x by positivity)
  rw [Real.exp_add] at h₂ h₃ ⊢
  linarith

theorem compose {f g L M : Operator D → Operator D} {a b r c d s : ℝ}
    (hf : Fits f L a b r) (hg : Fits g M c d s) :
    Fits (g ∘ f) (fun X => L X + M X) (a+c) (b+d+c*(a+b)) (r+s) := by
  have hmove := step_move hf
  obtain ⟨ha,hb,hr,hl,hl',hf',hre⟩ := hf
  obtain ⟨hc,hd,hs,hm,hm',hg',hse⟩ := hg
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · intro X Y
    dsimp only
    rw [hl,hm]
    abel
  · intro X
    rw [add_mul]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (hl' X) (hm' X))
  · intro X
    rw [add_comm, Real.exp_add, mul_assoc]
    exact (hg' _).trans (mul_le_mul_of_nonneg_left (hf' X) (Real.exp_pos _).le)
  · intro X
    have he : (g ∘ f) X - (X + (L X + M X)) =
        (g (f X) - (f X + M (f X))) + M (f X - X) + (f X - (X + L X)) := by
      rw [Function.comp_apply, hm]
      abel
    rw [he]
    refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add
      ((Matrix.traceNorm_add_le _ _).trans (add_le_add (hse _) ((hm' _).trans
        (mul_le_mul_of_nonneg_left (hmove X) hc)))) (hre X)).trans ?_)
    exact compose_scalar (Matrix.traceNorm_nonneg X) (hf' X) ha hb hc hd hs

/-- Mixed terms of an ordered pass, counted once per ordered pair of positions. -/
def passCost (m : ℕ) (a b : ℝ) : ℝ :=
  m * b + ((m : ℝ) * (m - 1) / 2) * a * (a + b)

theorem passCost_succ (m : ℕ) (a b : ℝ) :
    passCost (m+1) a b = b + passCost m a b + (m * a) * (a+b) := by
  unfold passCost
  push_cast
  ring

theorem passCost_nonneg (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ passCost m a b := by
  induction m with
  | zero => simp [passCost]
  | succ n ih => rw [passCost_succ]; positivity

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
