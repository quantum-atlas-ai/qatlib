/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local extremum tests for a positive real eigenvector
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

variable {u : Fin (n+1) → ℝ} {E : ℝ}

/-- A local maximum can occur only where the row sum is at most the eigenvalue. -/
theorem peak_low (hs : s ≤ 1) (he : well n s *ᵥ u = E • u) {i : Fin (n+1)}
    (hp : 0 < u i) (hm : ∀ j, near i j → u j ≤ u i) :
    floorEnergy n i.val s ≤ E := by
  apply le_of_mul_le_mul_right _ hp
  have h : ∑ j, well n s i j * u j = E*u i := congrFun he i
  rw [← h,← row_floor,sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i=j
  · rw [hij]
  by_cases hj : near i j
  · exact mul_le_mul_of_nonpos_left (hm j hj) (well_off n hs i j hij)
  rw [far_zero hj,zero_mul,zero_mul]

/-- A local minimum can occur only where the row sum is at least the eigenvalue. -/
theorem trough_high (hs : s ≤ 1) (he : well n s *ᵥ u = E • u) {i : Fin (n+1)}
    (hp : 0 < u i) (hm : ∀ j, near i j → u i ≤ u j) :
    E ≤ floorEnergy n i.val s := by
  apply le_of_mul_le_mul_right _ hp
  have h : ∑ j, well n s i j * u j = E*u i := congrFun he i
  rw [← h,← row_floor,sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i=j
  · rw [hij]
  by_cases hj : near i j
  · exact mul_le_mul_of_nonpos_left (hm j hj) (well_off n hs i j hij)
  rw [far_zero hj,zero_mul,zero_mul]

/-- No peak-trough-peak configuration can be supported at the ground energy. -/
theorem no_peaks (hn : 10000 ≤ n) (hs : s ∈ Icc (9999/10000:ℝ) 1)
    (hu : ∀ i, 0 < u i) (he : well n s *ᵥ u = groundEnergy (aux n s) • u)
    {a b c : Fin (n+1)} (hab : a < b) (hbc : b < c)
    (ha : ∀ i, near a i → u i ≤ u a) (hb : ∀ i, near b i → u b ≤ u i)
    (hc : ∀ i, near c i → u i ≤ u c) : False := by
  have h₁ := peak_low hs.2 he (hu a) ha
  have h₂ := trough_high hs.2 he (hu b) hb
  have h₃ := peak_low hs.2 he (hu c) hc
  have h₄ : 4*n ≤ 5*a.val := by
    by_contra! h
    exact (remote_floor hn hs h.le).not_ge h₁
  have hch := floor_chord h₄ (show a.val < b.val from hab) (show b.val < c.val from hbc)
    (by omega) ⟨by linarith [hs.1],hs.2⟩
  have hx : (a.val:ℝ) < b.val := by exact_mod_cast (show a.val < b.val from hab)
  have hy : (b.val:ℝ) < c.val := by exact_mod_cast (show b.val < c.val from hbc)
  linarith only [hch,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hy.le),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hx.trans hy).le),
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hx.le)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
