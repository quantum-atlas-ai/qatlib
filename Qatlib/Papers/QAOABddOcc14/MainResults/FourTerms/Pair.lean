/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform pair of induced signs without independence of the three fields
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms

variable {n : ℕ}

open scoped BigOperators
open Moments Incidence Readout

variable {A : E3Instance n} {p : Triple n}

/-- Product of the signs at the indicated two marked sites. -/
def parity (i j : Fin n) (c : Basis n) := (bitSign c i : ℝ) * bitSign c j

private theorem unchanged {i j : Fin n} (h : j ≠ i) (c : Basis n) :
    bitSign (toggle i c) j = bitSign c j := by
  simp [bitSign,toggle,Readout.flip,h]

private theorem halve {α : Type} [Fintype α] (e : Equiv.Perm α)
    (u v : α → ℝ) (h : ∀ x, u (e x) = -u x) (hv : ∀ x, v (e x) = v x)
    (hu : ∀ x, u x = 1 ∨ u x = -1) (f : ℝ → ℝ → ℝ) :
    (𝔼 x, f (u x) (v x)) = 1/2 * 𝔼 x, (f 1 (v x) + f (-1) (v x)) := by
  have he : (𝔼 x, f (u (e x)) (v (e x))) = 𝔼 x, f (u x) (v x) :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have hx (x : α) : f (u x) (v x) + f (u (e x)) (v (e x)) =
      f 1 (v x) + f (-1) (v x) := by
    rw [h,hv]
    rcases hu x with hx|hx <;> simp [hx,add_comm]
  simp_rw [← hx]
  rw [Finset.expect_add_distrib,he]
  ring

/-- The products z₂z₃ and z₁z₃ are two independent fair signs on the
uniform cube. Their product is z₁z₂, so only four patterns occur. -/
theorem four (p : Triple n) (f : ℝ → ℝ → ℝ) :
    (𝔼 x, f (parity p.second p.third x) (parity p.first p.third x)) =
      1/4 * (f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)) := by
  have h (i j : Fin n) (x : Basis n) : parity i j x = 1 ∨ parity i j x = -1 := by
    unfold parity
    rw [← sq_eq_one_iff,mul_pow,sign_sq,sign_sq,one_mul]
  rw [halve (toggle p.second) (parity p.second p.third) (parity p.first p.third)
    (fun x => by simp only [parity,toggle_sign,unchanged p.second_lt.ne.symm,neg_mul])
    (fun x => by simp only [parity,unchanged p.first_lt.ne,unchanged p.second_lt.ne.symm])
    (h _ _) f]
  have h₂ := halve (toggle p.first) (parity p.first p.third) (fun _ => 0)
    (fun x => by simp only [parity,toggle_sign,
      unchanged (p.first_lt.trans p.second_lt).ne.symm,neg_mul])
    (fun _ => rfl) (h _ _) (fun y _ => f 1 y + f (-1) y)
  simp only [Fintype.expect_const] at h₂
  rw [h₂]
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms
