/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpinEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The defining spin equation

The explicit state satisfies Eq. (21) of arXiv:quant-ph/0201031v1.
Both neighboring amplitude formulas are polynomial in the half-angle
coordinates and remain valid when some amplitudes vanish.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real
variable {n w : ℕ}

private theorem edge_factors (h : w < n) :
    edge n w * √(Nat.choose n (w+1):ℝ) = ((n:ℝ)-w) * √(Nat.choose n w:ℝ) ∧
    edge n w * √(Nat.choose n w:ℝ) = ((w:ℝ)+1) * √(Nat.choose n (w+1):ℝ) := by
  have hc := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_succ_right_eq n w)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le] at hc
  push_cast at hc
  have hp : 0 ≤ (n:ℝ)-w := sub_nonneg.mpr (by exact_mod_cast h.le)
  unfold edge
  constructor
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [congrArg (fun a => a*((n:ℝ)-w)) hc]
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith [congrArg (fun a => a*((w:ℝ)+1)) hc]

private theorem shifts (h : w < n) (θ : ℝ) :
    sin θ * (1/2*edge n w * amplitude n θ (w+1)) =
      ((n:ℝ)-w) * prob θ * amplitude n θ w ∧
    sin θ * (1/2*edge n w * amplitude n θ w) =
      ((w:ℝ)+1) * (1-prob θ) * amplitude n θ (w+1) := by
  have hs := sin_two_mul (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hs
  rw [comp_prob,prob,hs,amplitude,amplitude,show n-w=n-(w+1)+1 by omega,
    pow_succ (sin _) w,pow_succ (cos _) (n-(w+1))]
  constructor
  · calc
      _ = (edge n w * √(Nat.choose n (w+1):ℝ)) *
        (sin (θ/2)^2 * sin (θ/2)^w * (cos (θ/2)^(n-(w+1)) * cos (θ/2))) := by ring
      _ = _ := by rw [(edge_factors h).1]; ring
  · calc
      _ = (edge n w * √(Nat.choose n w:ℝ)) *
        (cos (θ/2)^2 * (sin (θ/2)^w * sin (θ/2)) * cos (θ/2)^(n-(w+1))) := by ring
      _ = _ := by rw [(edge_factors h).2]; ring

private theorem rising (θ : ℝ) (i : Fin (n+1)) :
    sin θ * (upper n *ᵥ state n θ) i =
      ((n:ℝ)-i) * prob θ * state n θ i := by
  rw [upper_apply]
  split
  · exact (shifts (by omega : i.val < n) θ).1
  · have he : i.val = n := by omega
    simp [he]

private theorem falling (θ : ℝ) (i : Fin (n+1)) :
    sin θ * ((upper n)ᵀ *ᵥ state n θ) i =
      (i:ℝ) * (1-prob θ) * state n θ i := by
  cases i using Fin.cases with
  | zero => simp [mulVec,dotProduct,upper]
  | succ j =>
    unfold mulVec dotProduct
    rw [sum_eq_single_of_mem j.castSucc (mem_univ _)]
    · simpa only [transpose_apply,upper,of_apply,Fin.val_castSucc,Fin.val_succ,
        ite_true,Nat.cast_succ,state] using (shifts j.isLt θ).2
    · intro k _ hk
      have hh : k.val+1 ≠ j.succ.val := fun he => hk (Fin.ext (by simpa using he))
      simp only [transpose_apply,upper,of_apply,ite_eq_right hh,zero_mul]

/-- The longitudinal spin operator of Eq. (17). -/
def spinZ (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  diagonal (fun i => (n:ℝ)/2 - i)

/-- The full vector equality of Eq. (21), including both boundary layers. -/
theorem polarization (n : ℕ) (θ : ℝ) :
    (sin θ • spinSx n + cos θ • spinZ n) *ᵥ state n θ = ((n:ℝ)/2) • state n θ := by
  funext i
  have hd : (spinZ n *ᵥ state n θ) i = ((n:ℝ)/2-i)*state n θ i := by
    simp [spinZ,mulVec,dotProduct,diagonal_apply]
  rw [add_mulVec,smul_mulVec,smul_mulVec,spin_split,add_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hd,mul_add,rising,falling,prob_cos]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
