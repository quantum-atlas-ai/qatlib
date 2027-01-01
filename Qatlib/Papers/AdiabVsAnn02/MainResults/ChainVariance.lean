/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound from one-sided growth on a chain

Component ratios along the increasing weight direction suffice.
No lower bound on the smallest ground-state component is required,
which matters when the transverse field tends to zero.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Real Coherent
variable {n : ℕ} {x y : Fin (n+1) → ℝ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
variable {b d E : ℝ}

private theorem variance (hx : ∑ i, (x i)^2 = 1)
    (hy : ∑ i, (y i)^2 = 1) (ho : x ⬝ᵥ y = 0) (c : ℝ) :
    1 ≤ ∑ i, (y i-c*x i)^2 := by
  have hs (i) : (y i-c*x i)^2 = (y i)^2-2*c*(x i*y i)+c^2*(x i)^2 := by ring
  simp only [hs,sum_add_distrib,sum_sub_distrib,← mul_sum,hx,hy]
  change 1 ≤ 1-2*c*(x ⬝ᵥ y)+c^2*1
  rw [ho]
  linarith [sq_nonneg c]

private theorem telescope (k : Fin (n+1)) (z : Fin (n+1) → ℝ) {a r : ℝ}
    (hr : 0 ≤ r) (hh : ∀ i : Fin n, i.succ ≤ k → |a*(z i.succ-z i.castSucc)| ≤ r) :
    |a*(z k-z 0)| ≤ (n:ℝ)*r := by
  have h (j : Fin (n+1)) (hj : j ≤ k) : |a*(z j-z 0)| ≤ (j.val:ℝ)*r := by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hu := ih (le_trans (Fin.castSucc_le_succ i) hj)
      have he : a*(z i.succ-z 0) = a*(z i.succ-z i.castSucc)+a*(z i.castSucc-z 0) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add (hh _ hj) hu).trans_eq ?_)
      rw [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
      ring
  exact (h k le_rfl).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.le_of_lt_succ k.isLt)) hr)

/-- An orthogonal normalized vector has energy separated from that
of the positive eigenvector. Here b controls a weighted edge ratio
and d bounds all forward ratios of ground components. -/
theorem chain_variance (ha : A.IsHermitian) (hs : OffNonpos A)
    (hx : ∀ i, 0 < x i) (hx' : ∑ i, (x i)^2 = 1) (he : A *ᵥ x = E • x)
    (hy : ∑ i, (y i)^2 = 1) (ho : x ⬝ᵥ y = 0) (hg : 0 ≤ mean y A-E)
    (hb : 0 ≤ b)
    (hedge : ∀ i : Fin n, x i.succ ≤ b * (-(A i.castSucc i.succ)) * x i.castSucc)
    (hgrowth : ∀ j k, j ≤ k → x k ≤ d*x j) :
    1 ≤ ((n:ℝ)+1)*(n:ℝ)^2 * (d^2*b*(2*(mean y A-E))) := by
  let R := d^2*b*(2*(mean y A-E))
  let z := fun i => y i / x i
  have hp : 0 ≤ R := by unfold R; positivity
  have hincr (k : Fin (n+1)) (i : Fin n) (hi : i.succ ≤ k) :
      |x k*(z i.succ-z i.castSucc)| ≤ √R := by
    apply abs_le_sqrt
    have h₁ := pow_le_pow_left₀ (hx k).le (hgrowth _ _ hi) 2
    have h₂ := mul_le_mul_of_nonneg_left (hedge i) (hx i.succ).le
    have hh := edge_form ha hs hx he hy i.castSucc i.succ
    have h₃ : -(A i.castSucc i.succ)*x i.castSucc*x i.succ*
        (z i.succ-z i.castSucc)^2 ≤ 2*(mean y A-E) := by
      rw [sub_sq_comm]
      exact hh
    have h₄ : (x k)^2 ≤ d^2*b*(-(A i.castSucc i.succ))*x i.castSucc*x i.succ :=
      by linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg d)]
    rw [mul_pow]
    unfold R
    linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (z i.succ-z i.castSucc)),
      mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sq_nonneg d) hb)]
  have hv (k : Fin (n+1)) : (y k-z 0*x k)^2 ≤ (n:ℝ)^2*R := by
    have ht := telescope k z (sqrt_nonneg R) (hincr k)
    have hv' : x k*(z k-z 0) = y k-z 0*x k := by
      rw [mul_sub,show x k*z k = y k from mul_div_cancel₀ _ (hx k).ne',mul_comm (x k)]
    rw [hv'] at ht
    have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,mul_pow,sq_sqrt hp] at hu
    exact hu
  refine (variance hx' hy ho (z 0)).trans ((sum_le_sum (fun i _ => hv i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,← mul_assoc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
