/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoherentState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Neighboring amplitudes and transverse spin

We compute the two nonzero diagonals in the Hamming-weight basis of
Eqs. (18)–(22). No ratio of amplitudes is needed at polar angles.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real
variable {n w : ℕ}

/-- Adjacent-layer coupling with the spin factor one-half omitted. -/
def edge (n w : ℕ) := √(((w:ℝ)+1)*((n:ℝ)-w))

/-- The strictly upper part of the spin matrix. -/
def upper (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if i.val+1=j.val then (1/2:ℝ)*edge n i.val else 0

/-- The lower part is the transpose of the upper part. -/
theorem spin_split (n : ℕ) : spinSx n = upper n + (upper n)ᵀ := by
  ext i j
  simp only [spinSx,upper,edge,Matrix.add_apply,Matrix.transpose_apply,Matrix.of_apply]
  by_cases a : i.val+1=j.val
  · have b : j.val+1 ≠ i.val := by omega
    simp [a,b]
  by_cases b : j.val+1=i.val
  · have he : (i:ℝ) = (j:ℝ)+1 := by exact_mod_cast b.symm
    simp only [ite_eq_right a,ite_eq_left b,zero_add]
    rw [he,show (n:ℝ)-((j:ℝ)+1)+1 = n-j by ring]
  · simp [a,b]

/-- Only the next layer contributes to the upper step. -/
theorem upper_apply (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (upper n *ᵥ v) i =
      if h : i.val < n then (1/2:ℝ)*edge n i.val * v ⟨i.val+1,by omega⟩ else 0 := by
  unfold mulVec dotProduct
  by_cases h : i.val < n
  · let j : Fin (n+1) := ⟨i.val+1,by omega⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [upper,h,j]
    · intro k _ hk
      have hh : i.val+1 ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp [upper,hh]
  · have he (j : Fin (n+1)) : i.val+1 ≠ j.val := by omega
    simp [upper,he,h]

/-- The product of the two square-root binomial coefficients and
the coupling is an integer counting the remaining n-bit layers. -/
theorem edge_count (hw : w ≤ n) :
    √(Nat.choose (n+1) w:ℝ) * edge (n+1) w * √(Nat.choose (n+1) (w+1):ℝ) =
      ((n:ℝ)+1)*Nat.choose n w := by
  have h₁ := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq n w)
  have h₂ := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq n w)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : w ≤ n+1)] at h₂
  push_cast at h₁ h₂
  have hp : 0 ≤ (((n+1:ℕ):ℝ)-w) := sub_nonneg.mpr (by exact_mod_cast
    (show w ≤ n+1 by omega))
  apply (sq_eq_sq₀ (by unfold edge; positivity) (by positivity)).mp
  rw [edge,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
  calc
    _ = ((Nat.choose (n+1) w:ℝ) * ((n:ℝ)+1-w)) *
        ((Nat.choose (n+1) (w+1):ℝ) * ((w:ℝ)+1)) := by ring
    _ = _ := by rw [← h₁,← h₂]; ring

/-- Every neighboring product is proportional to a mass for one fewer
bit. This formula also holds when one of the amplitudes vanishes. -/
theorem edge_mean (hw : w ≤ n) (θ : ℝ) :
    amplitude (n+1) θ w * (1/2 * edge (n+1) w * amplitude (n+1) θ (w+1)) =
      (((n:ℝ)+1)/2 * sin (θ/2) * cos (θ/2)) * mass n (prob θ) w := by
  unfold amplitude mass
  rw [comp_prob,prob,Nat.succ_sub_succ_eq_sub,show n+1-w=n-w+1 by omega,
    pow_succ (sin _) w,pow_succ (cos _) (n-w)]
  calc
    _ = (√(Nat.choose (n+1) w:ℝ) * edge (n+1) w * √(Nat.choose (n+1) (w+1):ℝ)) *
        ((1/2:ℝ) * sin (θ/2) * cos (θ/2) *
          (sin (θ/2)^2)^w * (cos (θ/2)^2)^(n-w)) := by ring
    _ = _ := by rw [edge_count hw]; ring

/-- The expectation of the strict upper part is one half the full
transverse spin expectation. -/
theorem upper_mean (n : ℕ) (θ : ℝ) :
    mean (state n θ) (upper n) = (n:ℝ)/2 * sin (θ/2) * cos (θ/2) := by
  cases n with
  | zero => simp [mean,upper_apply]
  | succ n =>
    have he (i : Fin (n+1+1)) : state (n+1) θ i * (upper (n+1) *ᵥ state (n+1) θ) i =
        if i.val < n+1 then (((n:ℝ)+1)/2 * sin (θ/2) * cos (θ/2)) *
          mass n (prob θ) i.val else 0 := by
      rw [upper_apply]
      split
      · exact edge_mean (by omega) θ
      · exact mul_zero _
    simp only [mean,he]
    rw [Fin.sum_univ_eq_sum_range (fun w => if w < n+1 then
      (((n:ℝ)+1)/2*sin (θ/2)*cos (θ/2))*mass n (prob θ) w else 0),sum_range_succ]
    rw [ite_eq_right (lt_irrefl _),add_zero,Nat.cast_succ]
    refine (sum_congr rfl fun w hw => ite_eq_left (mem_range.mp hw)).trans ?_
    rw [← mul_sum,total,mul_one]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
