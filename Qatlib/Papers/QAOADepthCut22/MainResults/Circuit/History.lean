/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Evolution
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inserting complete sets on the ket side

A history records the register just before each of the `p` cost
layers. The endpoint is kept separately. The expansion works for
any input vector, including at depth zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {p : ℕ}

variable {X : Type}

/-- Register after the specified layer, or the prescribed endpoint
if this is the final layer. -/
def nextConfig (a : Fin p → X) (x : X) (r : Fin p) : X :=
  if h : r.val+1 < p then a ⟨r.val+1,h⟩ else x

/-- First input register. A zero-depth history has only its endpoint. -/
def firstConfig (a : Fin p → X) (x : X) : X :=
  if h : 0 < p then a ⟨0,h⟩ else x

private theorem next_zero (a : Fin p → X) (x y : X) :
    nextConfig (Fin.cons y a) x 0 = firstConfig a x := by
  by_cases hp : 0 < p
  · rw [nextConfig, firstConfig, dite_eq_left (by simp [hp]), dite_eq_left hp]
    exact Fin.cons_succ (α := fun _ : Fin (p+1) => X) y a ⟨0,hp⟩
  · simp [nextConfig,firstConfig,hp]

private theorem next_succ (a : Fin p → X) (x y : X) (r : Fin p) :
    nextConfig (Fin.cons y a) x r.succ = nextConfig a x r := by
  by_cases h : r.val+1 < p
  · simp only [nextConfig,Fin.val_succ,dite_eq_left h,dite_eq_left (Nat.succ_lt_succ h)]
    exact Fin.cons_succ (α := fun _ : Fin (p+1) => X) y a ⟨r.val+1,h⟩
  · simp [nextConfig,h]

/-- Matrix-element product along a fixed history. -/
def chain (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ)
    (a : Fin p → V → Bool) (x : V → Bool) : ℂ :=
  ∏ r, step (β r) (γ r) c (nextConfig a x r) (a r)

private theorem chain_cons (β γ : Fin (p+1) → ℝ) (c : (V → Bool) → ℝ)
    (a : Fin p → V → Bool) (x y : V → Bool) :
    chain β γ c (Fin.cons y a) x =
      step (β 0) (γ 0) c (firstConfig a x) y *
        chain (fun r => β r.succ) (fun r => γ r.succ) c a x := by
  rw [chain,Fin.prod_univ_succ]
  simp only [next_zero,Fin.cons_zero,next_succ,Fin.cons_succ,chain]

/-- Insert a computational basis resolution before every cost. -/
theorem circuit_apply (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ)
    (ψ : (V → Bool) → ℂ) (x : V → Bool) :
    (circuit p β γ c *ᵥ ψ) x =
      ∑ a : Fin p → V → Bool, ψ (firstConfig a x) * chain β γ c a x := by
  induction p generalizing ψ with
  | zero => simp [circuit,chain,firstConfig]
  | succ m ih =>
    rw [circuit,← Matrix.mulVec_mulVec,ih,
      ← (Fin.consEquiv (fun _ : Fin (m+1) => V → Bool)).sum_comp
        (fun a => ψ (firstConfig a x) * chain β γ c a x), Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = ψ (firstConfig (Fin.cons y a) x) * chain β γ c (Fin.cons y a) x
    rw [chain_cons]
    have hf : firstConfig (Fin.cons y a) x = y := by
      rw [firstConfig,dite_eq_left (Nat.succ_pos m)]
      exact Fin.cons_zero _ _
    rw [hf]
    ring

/-- Each path of the uniform initial state has the same starting
amplitude `2^{-n/2}`. -/
theorem state_apply (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (x : V → Bool) :
    state β γ c x = ∑ a : Fin p → V → Bool, plus V x * chain β γ c a x := by
  rw [state,circuit_apply]
  rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
