/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Prefix
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Counted scalar loops for message evaluation

One unit is a constant-size scalar cell, with random access to the
input bits and matrix and unit-cost arithmetic and elementary functions.
The counter follows the reduction, including inspected cells that give
zero. It is not a count of precision-dependent bit operations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

/-- Multiply one edge cell per iteration. -/
def product : (n : ℕ) → (Fin n → ℂ) → ℂ × ℕ
  | 0,_ => (1,0)
  | n+1,g =>
    let x := product n (fun i => g i.castSucc)
    (x.1 * g (Fin.last n), x.2 + 1)

theorem product_spec (n : ℕ) (g : Fin n → ℂ) :
    product n g = (∏ r, g r,n) := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product,ih,Fin.prod_univ_castSucc]

/-- Add a cell that has itself performed a counted computation. -/
def sum : (n : ℕ) → (Fin n → ℂ × ℕ) → ℂ × ℕ
  | 0,_ => (0,0)
  | n+1,g =>
    let x := sum n (fun i => g i.castSucc)
    let y := g (Fin.last n)
    (x.1 + y.1,x.2 + (y.2 + 1))

theorem sum_spec {n k : ℕ} (g : Fin n → ℂ × ℕ) (f : Fin n → ℂ)
    (h : ∀ i, g i = (f i,k)) : sum n g = (∑ i, f i,n * (k+1)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,ih _ (fun i => f i.castSucc) (fun i => h _),h,Fin.sum_univ_castSucc,
      Nat.succ_mul]

variable (β γ : Fin p → ℝ) (a : Bits p) (M : Fin p → Fin p → ℂ)

/-- The path prefactor, evaluated once per visit. -/
def factor :=
  let z := product (2*p) (fun i => q (edgeAngle β i) (a i.castSucc) (a i.succ))
  ((1/2:ℂ)*z.1,z.2+1)

theorem factor_spec : factor β a = (f β a,2*p+1) := by
  rw [factor,product_spec]
  rfl

variable {t : ℕ}

/-- Nested scans of the t×t block, masking the diagonal and lower half. -/
def pairs (h : t ≤ p) := sum t fun s => sum t fun r =>
  (if r < s then coupling γ a M (Fin.castLE h r) (Fin.castLE h s) else 0,0)

theorem pairs_spec (h : t ≤ p) : pairs γ a M h =
    (∑ s : Fin t, ∑ r : Fin t, if r < s then
      coupling γ a M (Fin.castLE h r) (Fin.castLE h s) else 0,t*(t+1)) := by
  unfold pairs
  refine sum_spec _ _ (fun s => ?_)
  simpa only [Nat.zero_add,Nat.mul_one] using
    (sum_spec (n := t) (k := 0) _ (fun r => if r < s then
      coupling γ a M (Fin.castLE h r) (Fin.castLE h s) else 0)
      (fun _ => rfl))

def message (h : t ≤ p) :=
  let d := sum t fun s => (diagonal γ a (Fin.castLE h s),0)
  let u := pairs γ a M h
  (Complex.exp (-d.1-u.1), d.2+u.2+1)

theorem message_spec (h : t ≤ p) (ha : T a ≤ t) :
    message γ a M h = (Complex.exp (exponent γ a M),t + t*(t+1) + 1) := by
  rw [message,pairs_spec,← truncated_eq γ a M h ha]
  have hd := sum_spec (n := t) (k := 0) (fun s => (diagonal γ a (Fin.castLE h s),0))
    (fun s => diagonal γ a (Fin.castLE h s)) (fun _ => rfl)
  rw [hd]
  simp only [truncated,Nat.zero_add,Nat.mul_one]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
