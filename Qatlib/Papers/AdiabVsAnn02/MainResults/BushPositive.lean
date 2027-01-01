/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainPositive
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite bush gaps at nonzero multipliers

The root coupling connects the two weight chains when its multiplier
is positive. The sign equivalence covers negative multipliers, and
the diagonal endpoint has a unique zero. These statements leave the
size dependence of the positive gap open.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix
variable {n : ℕ} {d s : ℝ}

private theorem card_bush (n : ℕ) : 2 ≤ Fintype.card (Fin 2 × Fin (n+1)) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

private theorem leaf (n : ℕ) (d s : ℝ) (b : Fin 2) (i j : Fin (n+1)) (h : i ≠ j) :
    bushHLam n d s (b,i) (b,j) = (1-s)*unitDriver n i j := by
  simp [bushHLam,bushH0Lam,bushHP,h,unitDriver,bushB]

private theorem root (n : ℕ) (hd : 0 < d) (hs : s < 1) (a b : Fin 2) (hab : a ≠ b)
    (i : Fin (n+1)) :
    bushHLam n d s (a,i) (b,i) < 0 := by
  have hx : (a,i) ≠ (b,i) := fun e => hab (congrArg Prod.fst e)
  have hp : 0 < 1-s := sub_pos.mpr hs
  simp only [bushHLam,bushH0Lam,bushBitA,bushHP,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,diagonal_apply_ne _ hx,ite_eq_right hab,ite_true,mul_one,zero_mul,
    add_zero,mul_zero]
  exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg (by positivity) (by norm_num))

private theorem bush_off (n : ℕ) (hd : 0 < d) (hs : s < 1) : OffNonpos (bushHLam n d s) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  by_cases hab : a=b
  · subst b
    have hh : i ≠ j := fun e => h (by rw [e])
    rw [leaf _ _ _ _ _ _ hh]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.le) (driver_off n i j hh)
  by_cases hij : i=j
  · subst j
    exact (root n hd hs a b hab i).le
  simp [bushHLam,bushH0Lam,bushHP,hab,hij]

private theorem bush_interior (n : ℕ) (hd : 0 < d) (hs : s < 1) :
    0 < bushLamGapAt n d s := by
  have ha := bushHLam_isHermitian n d s
  have ho := bush_off n hd hs
  apply gap_of_index ha (card_bush n) (0,0)
  intro z hz x he hx
  have hi (b : Fin 2) : x (b,0) = 0 := by
    by_cases hb : 0=b
    · rwa [← hb]
    exact propagate ha ho hz he hx (root _ hd hs _ _ hb 0)
  funext p
  obtain ⟨b,i⟩ := p
  change x (b,i) = 0
  induction i using Fin.induction with
  | zero => exact hi b
  | succ i ih =>
    have hh : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    apply propagate ha ho hz he ih
    rw [leaf _ _ _ _ _ _ hh]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) (driver_step i)

private theorem bush_end (n : ℕ) (d : ℝ) : 0 < bushLamGapAt n d 1 := by
  apply diagonal_positive (bushHLam_isHermitian n d 1) (card_bush n)
    (fun p => bushCost n (decide (p.1 = 0)) p.2.val)
    (by simp [bushHLam,bushHP]) (0,Fin.last n)
  rintro ⟨a,i⟩ h
  by_cases ha : a=0
  · subst a
    have hi : i.val ≠ n := fun e => h (by rw [show i=Fin.last n from Fin.ext e])
    have hl : (i.val:ℝ) < n := by exact_mod_cast (show i.val < n by omega)
    simpa [bushCost] using sub_pos.mpr hl
  simp [bushCost,ha]

/-- A positive multiplier makes the finite minimum strictly positive. -/
theorem bush_positive (n : ℕ) (hd : 0 < d) : 0 < bushLamGap n d := by
  obtain ⟨s,hs,he⟩ := bush_attains n d
  rw [← he]
  rcases hs.2.eq_or_lt with h|h
  · exact h.symm ▸ bush_end n d
  exact bush_interior n hd h

/-- Positivity extends to negative multipliers by sign equivalence. -/
theorem bush_nonzero (n : ℕ) (hd : d ≠ 0) : 0 < bushLamGap n d := by
  rcases hd.lt_or_gt with h|h
  · rw [← bush_sign_minimum]
    exact bush_positive n (neg_pos.mpr h)
  exact bush_positive n h

/-- The finite minimum in Eq. (43) is strictly positive. -/
theorem original_bush_positive (n : ℕ) : 0 < bushGap n := by
  have he (s : ℝ) : bushLamGapAt n 1 s = bushGapAt n s := by
    unfold bushLamGapAt bushGapAt
    congr 1
    exact bushHLam_one n s
  simpa only [bushLamGap,funext he,bushGap] using bush_positive n zero_lt_one

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
