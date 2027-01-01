/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Poincaré estimate centered at a maximum of the confined ground vector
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

/-- Compare the ratio at any weight with the ratio at a maximum.
There is no lower bound on the smallest component in this estimate. -/
theorem anchor_bound (hn : 10000 ≤ n) (hs : s ∈ Ico (9999/10000:ℝ) 1)
    (hx : ∀ i, 0 < x i) (he : well n s *ᵥ x = groundEnergy (aux n s) • x)
    (hy : ∑ i, y i^2 = 1) (j : Fin (n+1)) (hj : ∀ i, x i ≤ x j) (i : Fin (n+1)) :
    |y i-y j/x j*x i| ≤ (n:ℝ)*√(4*(mean y (well n s)-groundEnergy (aux n s))/(1-s)) := by
  let z := fun k => y k/x k
  have h : y i-y j/x j*x i = x i*(z i-z j) := by
    rw [mul_sub,show x i*z i=y i from mul_div_cancel₀ _ (hx i).ne']
    ring
  rw [h]
  have h0 : s ∈ Icc (9999/10000:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  rcases le_total i j with hij|hji
  · have hf (k) (h₁ : i ≤ k) (h₂ : k ≤ j) : x i ≤ x k := by
      simpa only [min_eq_left (hj i)] using no_valley hn h0 hx he h₁ h₂
    rw [← neg_sub (z j),mul_neg,abs_neg]
    apply walk (sqrt_nonneg _) z i j hij
    intro k h₁ h₂
    exact step_bound hn hs.2 hx he hy (hx i).le k
      (hf _ h₁ ((Fin.castSucc_le_succ k).trans h₂))
      (hf _ (h₁.trans (Fin.castSucc_le_succ k)) h₂)
  · have hf (k) (h₁ : j ≤ k) (h₂ : k ≤ i) : x i ≤ x k := by
      simpa only [min_eq_right (hj i)] using no_valley hn h0 hx he h₁ h₂
    apply walk (sqrt_nonneg _) z j i hji
    intro k h₁ h₂
    exact step_bound hn hs.2 hx he hy (hx i).le k
      (hf _ h₁ ((Fin.castSucc_le_succ k).trans h₂))
      (hf _ (h₁.trans (Fin.castSucc_le_succ k)) h₂)

/-- Norm lost by subtracting a scalar multiple of an orthogonal vector. -/
theorem orth_norm (hx : ∑ i, x i^2 = 1) (hy : ∑ i, y i^2 = 1)
    (ho : x ⬝ᵥ y = 0) (c : ℝ) : 1 ≤ ∑ i, (y i-c*x i)^2 := by
  have hm (k) : (y k-c*x k)^2 = y k^2-2*c*(x k*y k)+c^2*x k^2 := by ring
  simp only [hm,sum_add_distrib,sum_sub_distrib,← mul_sum,hx,hy]
  change 1 ≤ 1-2*c*(x ⬝ᵥ y)+c^2*1
  rw [ho]
  linarith [sq_nonneg c]

/-- The well has a gap at least linear in the distance to the endpoint,
up to an explicit cubic factor. -/
theorem gap_late (hn : 10000 ≤ n) (hs : s ∈ Ico (9999/10000:ℝ) 1) :
    1-s ≤ 4*((n:ℝ)+1)*n^2*lowTwoGapD (well n s) (well_self n s) := by
  obtain ⟨x,y,hx,hu,he,hy,ho,hm⟩ := witness hn hs.2
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let g := lowTwoGapD (well n s) (well_self n s)
  let r := 4*g/(1-s)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (lowTwoGapD_nonneg _ _))
    (sub_nonneg.mpr hs.2.le)
  have ha (i) : (y i-y j/x j*x i)^2 ≤ (n:ℝ)^2*r := by
    have hb := anchor_bound hn hs hx he hy j (fun k => hj k (Finset.mem_univ _)) i
    rw [hm,add_sub_cancel_left] at hb
    have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow,sq_sqrt hr] at ht
    exact ht
  have hd := (orth_norm hu hy ho (y j/x j)).trans (sum_le_sum (fun k _ => ha k))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hd
  unfold r at hd
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hs.2)] at hd
  change 1-s ≤ 4*((n:ℝ)+1)*n^2*g
  linarith only [hd]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
