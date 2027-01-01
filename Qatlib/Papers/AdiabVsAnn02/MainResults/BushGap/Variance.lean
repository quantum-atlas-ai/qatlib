/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance controlled by one chain and one additional edge

Use each off-branch layer as an intermediate vertex for its on-branch
partner. Telescoping from the first off vertex to the endpoint of interest
requires at most n+1 edges and never follows the costly on chain.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Real

variable {x y : Site n → ℝ} {A : Matrix (Site n) (Site n) ℝ}

/-- Weighted increment along one oriented edge of the selected paths.
The root of the square bound is multiplied by the amplitude at the
eventual endpoint z. -/
theorem increment (ha : A.IsHermitian) (ho : OffNonpos A)
    (hx : ∀ i, 0 < x i) (he : A *ᵥ x = E • x) (hy : ∑ i, (y i)^2 = 1)
    {b D : ℝ} (hb : 0 ≤ b) {i j z : Site n}
    (hi : x j ≤ b * (-(A i j)) * x i) (hz : x z ≤ D*x j) :
    |x z * (y j/x j-y i/x i)| ≤ √(D^2*b*(2*(mean y A-E))) := by
  apply abs_le_sqrt
  have h₁ := pow_le_pow_left₀ (hx z).le hz 2
  have h₂ := mul_le_mul_of_nonneg_left hi (hx j).le
  have h₃ : -(A i j)*x i*x j*(y j/x j-y i/x i)^2 ≤ 2*(mean y A-E) := by
    rw [sub_sq_comm]
    exact edge_form ha ho hx he hy i j
  have h₄ : (x z)^2 ≤ D^2*b*(-(A i j))*x i*x j :=
    by linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg D)]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (y j/x j-y i/x i)),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sq_nonneg D) hb)]

private theorem telescope (z : Site n) (f : Site n → ℝ) {a r : ℝ} (hr : 0 ≤ r)
    (hl : ∀ i : Fin n, i.succ ≤ z.2 → |a*(f (1,i.succ)-f (1,i.castSucc))| ≤ r)
    (ht : |a*(f z-f (1,z.2))| ≤ r) : |a*(f z-f (1,0))| ≤ ((n:ℝ)+1)*r := by
  have h (j : Fin (n+1)) (hj : j ≤ z.2) :
      |a*(f (1,j)-f (1,0))| ≤ (j.val:ℝ)*r := by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hu := ih (le_trans (Fin.castSucc_le_succ i) hj)
      have he : a*(f (1,i.succ)-f (1,0)) =
          a*(f (1,i.succ)-f (1,i.castSucc))+a*(f (1,i.castSucc)-f (1,0)) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add (hl _ hj) hu).trans_eq ?_)
      rw [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
      ring
  have he : a*(f z-f (1,0)) = a*(f z-f (1,z.2))+a*(f (1,z.2)-f (1,0)) := by ring
  rw [he]
  have hz : (z.2.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ z.2.isLt
  exact (abs_add_le _ _).trans ((add_le_add ht (h z.2 le_rfl)).trans
    (by linarith [mul_le_mul_of_nonneg_right hz hr]))

private theorem orthogonal_variance (hx : ∑ i, (x i)^2 = 1)
    (hy : ∑ i, (y i)^2 = 1) (ho : x ⬝ᵥ y = 0) (c : ℝ) :
    1 ≤ ∑ i, (y i-c*x i)^2 := by
  have hs (i) : (y i-c*x i)^2 = (y i)^2-2*c*(x i*y i)+c^2*(x i)^2 := by ring
  simp only [hs,sum_add_distrib,sum_sub_distrib,← mul_sum,hx,hy]
  change 1 ≤ 1-2*c*(x ⬝ᵥ y)+c^2*1
  rw [ho]
  linarith [sq_nonneg c]

/-- Any normalized orthogonal pair forces a lower bound on the
uniform weighted squared increment allowance R. -/
theorem variance (hx : ∀ i, 0 < x i) (hx' : ∑ i, (x i)^2 = 1)
    (hy : ∑ i, (y i)^2 = 1) (ho : x ⬝ᵥ y = 0) {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ z : Site n, ∀ i : Fin n, i.succ ≤ z.2 →
      |x z*(y (1,i.succ)/x (1,i.succ) - y (1,i.castSucc)/x (1,i.castSucc))| ≤ √R)
    (ht : ∀ j, |x (0,j)*(y (0,j)/x (0,j) - y (1,j)/x (1,j))| ≤ √R) :
    1 ≤ 2*((n:ℝ)+1)^3*R := by
  let f (z : Site n) := y z / x z
  have h (z : Site n) : |x z*(f z-f (1,z.2))| ≤ √R := by
    rcases z with ⟨a,i⟩
    fin_cases a
    · exact ht i
    · simp [Real.sqrt_nonneg]
  have hv (z : Site n) : (y z-f (1,0)*x z)^2 ≤ ((n:ℝ)+1)^2*R := by
    have hh := telescope z f (sqrt_nonneg R) (hl z) (h z)
    have he : x z*(f z-f (1,0)) = y z-f (1,0)*x z := by
      rw [mul_sub,show x z*f z = y z from mul_div_cancel₀ _ (hx z).ne',mul_comm (x z)]
    rw [he] at hh
    have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,sq_sqrt hR] at hu
    exact hu
  refine (orthogonal_variance hx' hy ho (f (1,0))).trans
    ((sum_le_sum (fun z _ => hv z)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
