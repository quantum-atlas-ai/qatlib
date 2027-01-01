/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricCouplings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential decay from the exact tridiagonal equation

Every normalized eigenstate at or below the uniform trial energy
is small near the cut. The proof works one lattice layer at a time
and does not require a nonvanishing wavefunction.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Finset Matrix Coherent
variable {n w q : ℕ} {s E : ℝ} {v : Fin (n+1) → ℝ}

private theorem lower_apply (v : Fin (n+1) → ℝ) (hl : 0 < w) (hr : w < n) :
    ((upper n)ᵀ *ᵥ v) ⟨w,by omega⟩ =
      (1/2:ℝ)*edge n (w-1)*v ⟨w-1,by omega⟩ := by
  unfold mulVec dotProduct
  rw [sum_eq_single_of_mem (⟨w-1,by omega⟩ : Fin (n+1)) (mem_univ _)]
  · simp [upper,Nat.sub_add_cancel hl]
  · intro j _ hj
    have hh : j.val+1 ≠ w := fun h => hj (Fin.ext (by dsimp; omega))
    simp [upper,hh]

/-- The component equation at each non-endpoint site of Hamming space. -/
theorem row_equation (he : symH q n s *ᵥ v = E • v) (hl : 0 < w) (hr : w < n) :
    (onsite q n w s-E) * v ⟨w,by omega⟩ =
      hopping n (w-1) s * v ⟨w-1,by omega⟩ + hopping n w s * v ⟨w+1,by omega⟩ := by
  have h := congrFun he (⟨w,by omega⟩ : Fin (n+1))
  rw [symH,spinH0,unitDriver,spin_split,symHP,add_mulVec,smul_mulVec,smul_mulVec,
    smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec,add_mulVec] at h
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,upper_apply,
    lower_apply v hl hr,dite_eq_left hr,mulVec_diagonal] at h
  unfold onsite hopping
  linarith only [h]

/-- Every single component of a normalized vector has magnitude at most one. -/
theorem component_bound {ι : Type} [Fintype ι] {x : ι → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (j : ι) : |x j| ≤ 1 := by
  have h : (x j)^2 ≤ 1 := hx ▸ single_le_sum
    (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using h)

private theorem contract {a b c x y z r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (he : c*z = a*x+b*y) (hs : a+b ≤ rate*c) (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) : |z| ≤ r*rate := by
  apply le_of_mul_le_mul_left _ hc
  calc
    c*|z| = |a*x+b*y| := by rw [← he,abs_mul,abs_of_pos hc]
    _ ≤ |a*x|+|b*y| := abs_add_le _ _
    _ ≤ a*r+b*r := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ ≤ c*(r*rate) := by linarith only [mul_le_mul_of_nonneg_right hs hr]

/-- Uniform exponential decay at depth d in the strip, for an exact
eigenvector of Eq. (20) with energy at most the uniform trial value. -/
theorem decay (hq : 3 ≤ q) (hn : 10000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : symH q n s *ᵥ v = E • v) (hv : ∑ i, v i ^ 2 = 1) (hE : E ≤ s*trial q n)
    (d : ℕ) (i : Fin (n+1)) (hi : Interior n i.val d) : |v i| ≤ rate^d := by
  induction d generalizing i with
  | zero => simpa using component_bound hv i
  | succ d ih =>
    obtain ⟨hl,hr,hx,hy,hw⟩ := neighbors hi
    obtain ⟨hp,hc⟩ := row_margin hq hn hw hs hE
    rw [pow_succ]
    exact contract (hopping_nonneg _ _ hs.2) (hopping_nonneg _ _ hs.2) hp
      (row_equation he hl hr) hc (pow_nonneg rate_bounds.1.le d)
      (ih ⟨i.val-1,by omega⟩ hx) (ih ⟨i.val+1,by omega⟩ hy)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
