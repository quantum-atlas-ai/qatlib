/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Bowl
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapGround
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exclusion of remote minima for the last part of the interpolation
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

/-- The endpoint energy is within a fixed small fraction of its leading term. -/
theorem cost_last (hn : 10000 ≤ n) :
    (33/200:ℝ)*(n:ℝ)^3 ≤ cost13 3 n n ∧ cost13 3 n n ≤ (n:ℝ)^3/6 := by
  rw [(right_trial (by omega : 1 ≤ n)).1,pairs]
  have h : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 99/100*(n:ℝ)^2 ≤ (n-1:ℝ)*(n-2:ℝ) := by nlinarith
  have h₂ : ((n:ℝ)-1)*(n-2:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]

/-- Away from the last fifth, confinement or the cubic itself raises the cost. -/
theorem remote_cost (hn : 10000 ≤ n) (hw : 5*w ≤ 4*n) :
    (17/100:ℝ)*(n:ℝ)^3 ≤ cost13 3 n w+penalty n w := by
  have h : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (5:ℝ)*w ≤ 4*n := by exact_mod_cast hw
  by_cases hb : 7*w ≤ 3*n
  · rw [penalty,ite_eq_left hb]
    have hc : 0 ≤ cost13 3 n w :=
      le_trans (by positivity) (cubic_lower (by omega : 4 ≤ n) (le_refl 3) (by omega : w ≤ n))
    linarith only [hc,show 0 ≤ (n:ℝ)^3 by positivity]
  have hc : (3:ℝ)*n ≤ 7*w := by exact_mod_cast (show 3*n ≤ 7*w by omega)
  have ha₁ : (n:ℝ)/5 ≤ n-w := by linarith
  have ha₂ : (n:ℝ)/6 ≤ n-w-1 := by linarith
  have ha₃ : 2*(n:ℝ) ≤ 7*w-n+2 := by linarith
  have hd := mul_le_mul (mul_le_mul ha₁ ha₂ (by positivity) (by linarith))
    ha₃ (by positivity) (mul_nonneg (by linarith) (by linarith))
  linarith only [hd,(cost_last hn).1,terminal_factor n w,(penalty_bounds n w).1,
    show 0 ≤ (n:ℝ)^3 by positivity]

/-- The lower contribution agrees with the preceding upper coupling. -/
theorem lower_prev (n : ℕ) (hw : 1 ≤ w) : lower n w = edge n (w-1) := by
  rw [lower,edge,Nat.cast_sub hw,Nat.cast_one]
  congr 1
  ring

/-- The incident weighted degree remains controlled at both boundary vertices. -/
theorem span_cap (hw : w ≤ n) : spanEdge n w ≤ 2*(n:ℝ) := by
  have h₁ : lower n w ≤ n := by
    by_cases hv : w=0
    · simp [hv,lower]
    rw [lower_prev n (by omega : 1 ≤ w)]
    exact (edge_range (by omega : w-1 < n)).2
  have h₂ : edge n w ≤ n := by
    rcases hw.eq_or_lt with rfl|h
    · simp [edge]
    exact (edge_range h).2
  unfold spanEdge
  linarith only [h₁,h₂]

/-- A lower bound for every allowed edge and an upper bound for the prefactor. -/
theorem width_range (hn : 10000 ≤ n) (hs : s ≤ 1) :
    (1-s)/2 ≤ width n s ∧ width n s ≤ (1-s)*(n:ℝ)^2/2 := by
  have h : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1:ℝ) ≤ Nat.choose (n-1) 2 ∧ (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    constructor <;> nlinarith
  unfold width
  constructor <;> gcongr
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hc.1 (sub_nonneg.mpr hs)
  · exact hc.2

/-- An effective minimum at or below the ground energy has to lie in the last fifth. -/
theorem remote_floor (hn : 10000 ≤ n) (hs : s ∈ Icc (9999/10000:ℝ) 1)
    (hw : 5*w ≤ 4*n) : groundEnergy (aux n s) < floorEnergy n w s := by
  have hs₀ : 0 < s := by linarith [hs.1]
  have h := near_terminal (by omega : 4 ≤ n) ⟨hs₀.le,hs.2⟩
  have hw₀ : 0 ≤ width n s := by
    linarith only [(width_range hn hs.2).1,hs.2]
  have ht := (mul_le_mul_of_nonneg_left (span_cap (by omega : w ≤ n)) hw₀).trans
    (mul_le_mul_of_nonneg_right (width_range hn hs.2).2 (by positivity))
  have hp : (0:ℝ) < (n:ℝ)^3 := by
    have : 0 < n := by omega
    positivity
  have ha := mul_le_mul_of_nonneg_left (remote_cost hn hw) hs₀.le
  have hd : 0 ≤ (1-s)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (by positivity)) (by positivity)
  unfold floorEnergy onsite
  linarith only [h,ht,ha,hd,hp,mul_le_mul_of_nonneg_right hs.1 hp.le]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
