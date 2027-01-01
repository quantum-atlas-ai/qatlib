/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Shape
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Witness
public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted path comparison on both sides of a mode
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

variable {x y : Fin (n+1) → ℝ}

/-- Sum only the increments in the indicated interval. -/
theorem walk {a r : ℝ} (hr : 0 ≤ r) (z : Fin (n+1) → ℝ) (i j : Fin (n+1))
    (hij : i ≤ j)
    (he : ∀ k : Fin n, i ≤ k.castSucc → k.succ ≤ j → |a*(z k.succ-z k.castSucc)| ≤ r) :
    |a*(z j-z i)| ≤ (n:ℝ)*r := by
  have h (l : Fin (n+1)) (hl : i ≤ l) (hu : l ≤ j) : |a*(z l-z i)| ≤ (l.val:ℝ)*r := by
    induction l using Fin.induction with
    | zero =>
      rw [show i=0 from le_antisymm hl (Fin.zero_le _)]
      simp
    | succ k ih =>
      by_cases hk : i=k.succ
      · rw [hk,sub_self,mul_zero,abs_zero]
        positivity
      have hd : i ≤ k.castSucc := by
        have h₀ : i.val < k.val+1 := (show i < k.succ from lt_of_le_of_ne hl hk)
        exact Nat.le_of_lt_succ h₀
      have hp := ih hd ((Fin.castSucc_le_succ k).trans hu)
      have h₁ := abs_le.mp (he k hd hu)
      have h₂ := abs_le.mp hp
      rw [Fin.val_castSucc] at h₂
      rw [Fin.val_succ,Nat.cast_succ]
      apply abs_le.mpr
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  exact (h j hij le_rfl).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_of_lt_succ j.isLt) hr)

/-- A normalized excited vector divided by a positive ground vector has
controlled increments wherever both endpoints have amplitude at least a. -/
theorem step_bound (hn : 10000 ≤ n) (hs : s < 1) (hx : ∀ i, 0 < x i)
    (he : well n s *ᵥ x = groundEnergy (aux n s) • x)
    (hy : ∑ i, y i^2 = 1) {a : ℝ} (ha : 0 ≤ a)
    (i : Fin n) (h₁ : a ≤ x i.castSucc) (h₂ : a ≤ x i.succ) :
    |a*(y i.succ/x i.succ-y i.castSucc/x i.castSucc)| ≤
      √(4*(mean y (well n s)-groundEnergy (aux n s))/(1-s)) := by
  have h := edge_form (well_self n s) (well_off n hs.le) hx he hy i.castSucc i.succ
  rw [formTerm,sub_sq_comm] at h
  have hw := coupling_floor hn hs.le i
  have hb : 0 ≤ -well n s i.castSucc i.succ := by linarith only [hs,hw]
  have hmul := mul_le_mul (mul_le_mul hw h₁ ha hb) h₂ ha
    (mul_nonneg hb (hx i.castSucc).le)
  apply abs_le_sqrt
  rw [mul_pow,le_div_iff₀ (sub_pos.mpr hs)]
  linarith only [h,mul_le_mul_of_nonneg_right hmul
    (sq_nonneg (y i.succ/x i.succ-y i.castSucc/x i.castSucc))]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
