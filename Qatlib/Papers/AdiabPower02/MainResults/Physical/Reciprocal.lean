/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.SlotCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inverse occupation on the excited subspace

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Early

variable {p : Bool → ℝ}

/-- One marked coordinate eliminates the singularity in the shifted mean. -/
theorem shifted (n : ℕ) (hp : ∀ c, 0 ≤ p c) (h : p true + p false = 1) :
    ((n:ℝ)+1)*p true * mean p n (fun k => 1/(k+1)) ≤ 1 := by
  rw [← shift p n (fun k => 1/k)]
  refine le_trans (mono (n+1) hp (G := fun _ => 1) ?_) (total _ h).le
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

/-- The inequality includes occupation one, where division by zero omits the
ground mode after the shift. -/
theorem small_weights (k : ℕ) :
    (k:ℝ) * (1 / ((k:ℝ)-1)) ≤ 1 + 3 * (1 / ((k:ℝ)+1)) := by
  match k with
  | 0 | 1 => norm_num
  | j+2 =>
    push_cast
    rw [show (j:ℝ)+2-1 = j+1 by ring]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- A finite-size estimate with a uniform constant. The zero-occupation
term is zero, as required for the reduced resolvent. -/
theorem inverse (hn : 100 ≤ n) (hp : ∀ c, 0 ≤ p c) (h : p true + p false = 1)
    (hb : 1/2 ≤ p true) :
    ((n:ℝ)+1)*p true * mean p n (fun k => 1/k) ≤ 17/16 := by
  have hw := shift p n (fun k => 1/(k-1))
  simp only [add_sub_cancel_right] at hw
  rw [← hw]
  refine le_trans (mono (n+1) hp (G := fun k => 1 + 3 * (1 / (k+1))) small_weights) ?_
  have hm : mean p (n+1) (fun k => 1 + 3 * (1/(k+1))) =
      mean p (n+1) (fun _ => 1) + 3 * mean p (n+1) (fun k => 1/(k+1)) := by
    rw [mean,mean,mean,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm,total _ h]
  have hnn : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 48 ≤ (((n+1:ℕ):ℝ)+1)*p true := by
    push_cast
    nlinarith
  have hlow := shifted (n+1) hp h
  by_contra! hbad
  nlinarith [mul_le_mul_of_nonneg_right hx
    (show 0 ≤ mean p (n+1) (fun k => 1/(k+1)) by linarith)]

end Early

end Qatlib.Papers.AdiabPower02.MainResults.Physical
