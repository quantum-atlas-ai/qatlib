/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PlacementBound

@[expose] public section

/-!
# Counting the uncompressed matrix iteration

Evaluate a whole matrix contribution each time one path is visited.
In particular the exponential in Eq. (3.10) is shared by all entries.
There is no array indexed by histories.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

abbrev Square (p : ℕ) := Pos p → Pos p → ℂ

variable (β γ : Fin p → ℝ)

/-- One full scan for the quadratic form. -/
def denseExp (M : Square p) (a : Bits p) :=
  let z := sum (2*p+1) fun j => sum (2*p+1) fun k =>
    (M j k * (Gamma γ j : ℂ) * (Gamma γ k : ℂ) * zz (a j) (a k),0)
  (Complex.exp (-(1/2:ℂ) * z.1),z.2+1)

def expCost (p : ℕ) := (2*p+1)*(2*p+2)+1

theorem denseExp_spec (M : Square p) (a : Bits p) :
    denseExp γ M a = (Complex.exp (-(1/2:ℂ) * energy γ M a),expCost p) := by
  let g (j k : Pos p) := M j k * (Gamma γ j : ℂ) * (Gamma γ k : ℂ) * zz (a j) (a k)
  have h (j : Pos p) : sum (2*p+1) (fun k => (g j k,0)) = (∑ k, g j k,2*p+1) := by
    simpa only [Nat.zero_add,mul_one] using
      (sum_spec (fun k => (g j k,0)) (g j) (fun _ => rfl))
  have he := sum_spec (fun j => sum (2*p+1) (fun k => (g j k,0))) (fun j => ∑ k, g j k) h
  unfold denseExp
  rw [he]
  rfl

def outer (w : ℂ) (a : Bits p) : Square p := fun j k => w * zz (a j) (a k)

def denseCells (p k : ℕ) := (2*p+1) + (2*p+1) + k + 1 + (2*p+1)^2

def denseEntry (u : Bits p → ℂ × ℕ) (a : Bits p) : Square p × ℕ :=
  let z := factor β a
  let y := u a
  let w := z.1 * y.1
  (outer w a,(2*p+1) + z.2 + y.2 + 1 + (2*p+1)^2)

/-- Depth-first path scan updating the whole matrix accumulator. -/
def densePass (u : Bits p → ℂ × ℕ) :=
  walk (2*p+1) (fun a x => x + denseEntry β u a) 0

theorem densePass_spec {m k : ℕ} (u : Bits p → ℂ × ℕ)
    (h : ∀ a, u a = (H β γ m a,k)) :
    densePass β u = (G β γ m, (2*4^p)*denseCells p k) := by
  have he (a : Bits p) : denseEntry β u a =
      (outer (weight β γ m a) a, denseCells p k) := by
    rw [denseEntry,h,factor_spec]
    rfl
  rw [densePass,walk_sum _ _ (denseEntry β u) (fun _ _ => rfl),zero_add]
  refine Prod.ext ?_ ?_
  · funext j k
    simp only [he,Prod.fst_sum,Finset.sum_apply,outer,G_moment,moment]
  · simp only [he,Prod.snd_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,count p]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
