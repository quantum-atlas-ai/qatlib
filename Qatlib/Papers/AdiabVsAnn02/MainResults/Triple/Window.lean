/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Split
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite interpolation window with a macroscopic cost change
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking
variable {t a b : ℝ} {x y z : Fin (n+1) → ℝ}

private theorem linear (q : ℕ) (x : Fin (n+1) → ℝ) (s t : ℝ) :
    (1-s)*E q x t = (1-t)*E q x s+(t-s)*P q x := by
  rw [affine,affine]
  ring

private theorem comparison (hs : s ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : Ground (symH q n s) z) (hx : Ground (symH q n t) x) (hy : ∑ i, (y i)^2 = 1)
    (he : E q y s ≤ E q z s+32*width n^2) :
    (t-s)*(P q x-P q y) ≤ 32*width n^2 := by
  have h := mul_le_mul_of_nonneg_left (minimum hx hy) (sub_nonneg.mpr hs)
  rw [linear q x s t,linear q y s t] at h
  have h₁ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (minimum hz hx.1) (sub_nonneg.mpr ht.2)
  linarith only [h,h₁,h₂,mul_nonneg ht.1 (sq_nonneg (width n))]

/-- Existence of two physical interpolation points only two widths
apart at which every pair of normalized ground vectors has separated
expectations of the scaled problem cost. -/
def Window (q n : ℕ) (a : ℝ) :=
  ∃ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ t-s = 2*width n ∧
    ∀ x y, Ground (symH q n s) x → Ground (symH q n t) y → a ≤ P q x-P q y

/-- The compact constants and explicit finite-size conditions suffice
for the claimed change. -/
theorem finite_window (hq : 3 ≤ q) (hn : 1000000 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (H : Supports q a b)
    (hw : width n ≤ 1/10000) (hu : width n*((q:ℝ)/2+2) ≤ 1/1000)
    (he : 128*width n ≤ a) (hε : loss q b n ≤ a) : Window q n (a/2) := by
  obtain ⟨s,hs,h⟩ := balanced hq (by omega : 10000 ≤ n)
  obtain ⟨v,hv,hev,hb',_⟩ := h.resolve_left
    (symmetric_positive_at hq (by omega : 3 ≤ n) hs.2).ne'
  obtain ⟨hl,hr⟩ := split_norm hv.1 hb'
  obtain ⟨h₁,h₂⟩ := restrictions hq hn hs hv hev hb'
  have hp := (width_bounds (by omega : 10000 ≤ n)).1
  have h₃ (i : Fin (n+1)) (hi : cut n < i.val) : left v i = 0 := by simp [left,not_le.mpr hi]
  have h₄ (i : Fin (n+1)) (hi : i.val ≤ cut n) : right v i = 0 := by simp [right,hi]
  have hz : 32*width n^2 ≤ 1/1000 := by linarith only [pow_le_pow_left₀ hp.le hw 2]
  obtain ⟨h₅,h₆⟩ := interior hq hn hs hv hl hr h₃ h₄ h₁ h₂ hz
  have hc := cost_separation hb H ha hn ⟨hs.1,h₆⟩ hε hv hl hr h₃ h₄ h₁ h₂
  have hd := le_of_mul_le_mul_right (hu.trans h₅) (by positivity)
  have hleft : s-width n ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hd,by linarith⟩
  have hright : s+width n ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  refine ⟨_,_,hleft,hright,by ring,?_⟩
  intro x y hx hy
  have h₇ := comparison hs.2 hleft hv hx hr h₂
  have h₈ := comparison hs.2 hright hv hy hl h₁
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₇,h₈,mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_left he hp.le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
