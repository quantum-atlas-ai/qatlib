/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Maxima
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Area
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite comparison for the gap of the actual cubic matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {C g : ℝ} {y : ℕ → ℝ}

/-- Canonical path comparison on a chain with a prescribed bound for all cuts. -/
def Controlled (n : ℕ) (s : ℝ) (x : ℕ → ℝ) (C : ℝ) :=
  ∀ k, k < n → ∀ i j, i ≤ k → k < j → j ≤ n → (x i*x j)^2 ≤ C*flux n s x k

/-- An adjacent increment of a test vector divided by the ground vector
is controlled by the spectral excess. -/
theorem Mode.one_edge (h : Mode q n s x) (hy : ∑ i, (clip n y i)^2 = 1)
    (hg : mean (clip n y) (symH q n s)-mean (clip n x) (symH q n s) = g)
    (hk : k < n) : flux n s x k*(y k/x k-y (k+1)/x (k+1))^2 ≤ 2*g := by
  let a : Fin n := ⟨k,hk⟩
  have h₀ (i : Fin (n+1)) : 0 < clip n x i := h.pos (Nat.le_of_lt_succ i.isLt)
  have hh := edge_form (symH_isHermitian q n s) (symmetric_off q n h.time.2.le)
    h₀ h.eigen hy a.castSucc a.succ
  rw [formTerm,hg,adjacent,mul_assoc (hopping n a.val s)] at hh
  exact hh

/-- The squared minor between the ground state and a trial vector at
any two sites is bounded by one path length squared times the flux budget. -/
theorem Mode.two_sites (h : Mode q n s x) (hy : ∑ i, (clip n y i)^2 = 1)
    (hg : mean (clip n y) (symH q n s)-mean (clip n x) (symH q n s) = g) (hg' : 0 ≤ g)
    (hc : Controlled n s x C) (hC : 0 ≤ C) (hij : i ≤ j) (hj : j ≤ n) :
    (y i*x j-x i*y j)^2 ≤ (n:ℝ)^2*(C*(2*g)) := by
  have hi := h.pos (hij.trans hj)
  have hj' := h.pos hj
  rw [show y i*x j-x i*y j = x i*x j*(y i/x i-y j/x j) by field_simp]
  refine telescope (fun k => y k/x k) (by positivity) hij hj ?_
  intro k hl hr
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (hc k (hr.trans_le hj) i j hl hr hj) (sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.one_edge hy hg (hr.trans_le hj)) hC

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
