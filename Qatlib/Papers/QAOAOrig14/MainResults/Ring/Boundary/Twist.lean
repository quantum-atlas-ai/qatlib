/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Modes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Antiperiodic endpoint of the physical odd ring

In the ordinary odd ring the closing edge has the same cut reward
as all other edges. The prefix-flip amplitudes consequently pick
up a sign at the wrap, exactly canceling the sign from an odd
number of alternating Fourier factors.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Signed Signal
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ} (j : Site n)

/-- Sign of the shifted endpoint, negative only on the closing bond. -/
def twist : ℂ := if j = Fin.last (n+2) then -1 else 1

/-- The alternating character picks up precisely the endpoint sign
when it is shifted by one site. -/
theorem signed_succ (hn : Odd (n+3)) (k : Site n) :
    weight k (j+1) = weight k j * (-root k) * twist j := by
  rw [weight,weight,← pow_succ,Fin.val_add_one,twist]
  by_cases h : j = Fin.last (n+2)
  · subst j
    simp only [Fin.val_last,ite_true,pow_zero,Odd.neg_pow hn,root_pow,neg_mul,
      one_mul,neg_neg]
  · simp [h]

/-- Fourier transform of a shift with the sign at the wrap. -/
theorem signed_shift (hn : Odd (n+3)) (k : Site n) (a : Site n → ℂ) :
    (∑ i, weight k i * (twist i * a (i+1))) =
      -wave (-(2*theta k)) * ∑ i, weight k i * a i := by
  have hm : wave (-(2*theta k)) * root k = 1 := by
    rw [root,← wave_add,neg_add_cancel,wave]
    simp
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
  change _ = -wave (-(2*theta k)) * (weight k (i+1) * a (i+1))
  rw [signed_succ i hn]
  linear_combination -(weight k i * twist i * a (i+1)) * hm

/-- The first endpoint is always flipped. -/
theorem head_spin (x : Site n → Bool) :
    (spin ((flip (mask j) x) j) : ℂ) = -(spin (x j):ℂ) := by
  cases he : x j <;> simp [flip,mask,spin,he]

/-- The second endpoint is flipped just on the closing edge. -/
theorem tail_spin (x : Site n → Bool) :
    (spin ((flip (mask j) x) (j+1)) : ℂ) = twist j * spin (x (j+1)) := by
  by_cases h : j = Fin.last (n+2)
  · have he : flip (mask j) x (j+1) = !(x (j+1)) := by simp [flip,mask,h]
    rw [he,twist,ite_eq_left h]
    cases x (j+1) <;> simp [spin]
  · have he : ¬ (j+1).val ≤ j.val := by
      rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last _) h)]
      omega
    rw [twist,ite_eq_right h,one_mul]
    simp only [flip,Equiv.coe_fn_mk,mask,decide_eq_true_eq,ite_eq_right he]

variable (ψ : Ket n)

/-- Loss component, nonzero only when the two flipped bits agree. -/
def difference (x : Site n → Bool) :=
  let y := flip (mask j) x;
  -((spin (y j):ℂ) + (spin (y (j+1)):ℂ)) * ψ y

/-- Complementary component on the same flipped configuration. -/
def total (x : Site n → Bool) :=
  let y := flip (mask j) x;
  -((spin (y j):ℂ) - (spin (y (j+1)):ℂ)) * ψ y

/-- The loss component uses a signed shift of the first site coordinate. -/
theorem difference_eq (hs : symmetric ψ) (x : Site n → Bool) :
    difference j ψ x = right j ψ x - twist j * left (j+1) ψ x := by
  simp only [difference,head_spin,tail_spin,right,shifted_left j ψ hs]
  ring

/-- The complementary component uses the opposite sign. -/
theorem total_eq (hs : symmetric ψ) (x : Site n → Bool) :
    total j ψ x = right j ψ x + twist j * left (j+1) ψ x := by
  simp only [total,head_spin,tail_spin,right,shifted_left j ψ hs]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
