/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite position powers and exact conjugacy in occupation coordinates

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- Translated coordinate operator in the basis of occupation numbers. -/
def positionOp (n : ℕ) (f : ℕ → ℝ) := pivot • f + op n width f

/-- Iterated application of the translated coordinate. -/
def power (n : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | k+1, f => positionOp n (power n k f)

/-- A position moment as a multiplication operator on the physical spin. -/
def times (n k : ℕ) (g : ℕ → ℝ) (i : ℕ) := site n i^k*g i

/-- Moving to the translated coordinate introduces exactly one diagonal term. -/
theorem position_dual (h : Dual n f g) :
    Dual n (positionOp n f) (fun i => site n i*g i) := by
  have ht := h.combo (h.position width) pivot 1
  rw [one_smul,one_smul] at ht
  have he : (fun i => site n i*g i) = pivot • g + multiply n width g := by
    funext i
    simp only [site,Pi.add_apply,Pi.smul_apply,smul_eq_mul,multiply]
    ring
  rw [he]
  exact ht

/-- Exact conjugacy, with no limiting Hermite replacement. -/
theorem power_dual (h : Dual n f g) (k : ℕ) :
    Dual n (power n k f) (times n k g) := by
  induction k with
  | zero =>
    have he : times n 0 g = g := by funext i; simp [times]
    rwa [power,he]
  | succ k ih =>
    have he : times n (k+1) g = fun i => site n i*times n k g i := by
      funext i
      rw [times,times,pow_succ]
      ring
    rw [power,he]
    exact position_dual ih

/-- The powers are linear on arbitrary sequences, including the last two rows. -/
theorem power_combo (n k : ℕ) (f g : ℕ → ℝ) (x y : ℝ) :
    power n k (x • f+y • g) = x • power n k f+y • power n k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [power,ih]
    funext i
    simp only [positionOp,op,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Symmetry of every coordinate power. -/
theorem power_symm (n k : ℕ) (f g : ℕ → ℝ) :
    dot n f (power n k g) = dot n g (power n k f) := by
  obtain ⟨F,hF⟩ := dual_exists n f
  obtain ⟨G,hG⟩ := dual_exists n g
  rw [← dot_dual hF (power_dual hG k),← dot_dual hG (power_dual hF k),dot,dot]
  exact sum_congr rfl fun _ _ => by simp only [times];ring

/-- Always choose the occupation representation vanishing beyond the spin. -/
theorem short_dual (n : ℕ) (g : ℕ → ℝ) : ∃ f, Dual n f g ∧ Short (n+1) f := by
  obtain ⟨f,h⟩ := dual_exists n g
  let F := fun i => if i ≤ n then f i else 0
  have hh : StrongField.clip n F = StrongField.clip n f := by
    funext i
    simp only [StrongField.clip,F,ite_eq_left (Nat.le_of_lt_succ i.isLt)]
  refine ⟨F,?_,fun i hi => ite_eq_right (by omega)⟩
  rw [Dual,hh]
  exact h.symm

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
