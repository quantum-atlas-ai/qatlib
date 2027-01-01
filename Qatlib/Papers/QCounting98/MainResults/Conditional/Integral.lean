/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Post
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact support of a measured branch at an integral clock frequency
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Conditional

open Real (pi sqrt sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open scoped Classical

variable {P : ℕ} {φ f : ℝ}
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

variable {N : ℕ}

/-- At an integer frequency strictly below the midpoint the only good
raw labels are that frequency and its circular reflection. -/
theorem near_integer (k z : Fin P) (hk : 2*k.val < P) :
    near (k.val : ℝ) z ↔ z = k ∨ z = mirror k := by
  have h : near (k.val : ℝ) z ↔ k.val = sourceFold P z := by
    constructor
    · intro he
      obtain ⟨h₁,h₂⟩ := abs_lt.mp he
      have hl : sourceFold P z < k.val+1 := by
        exact_mod_cast (show (sourceFold P z : ℝ) < k.val+1 by linarith)
      have hu : k.val < sourceFold P z+1 := by
        exact_mod_cast (show (k.val : ℝ) < sourceFold P z+1 by linarith)
      omega
    intro he
    simp [near, he]
  rw [h, Fin.ext_iff, Fin.ext_iff]
  simp only [sourceFold, mirror]
  split <;> omega

/-- The desired frequency is on the lower half, including the empty-input
case. All joint residual masses then vanish separately. -/
theorem loss_zero (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (k : Fin P) (he : (P:ℝ)*phase N (sourceMarked F).card = k.val) (x : Fin N) :
    loss P U F (k.val : ℝ) x = 0 := by
  have hh : 4*k.val ≤ P := by
    have hu := (phase_range U.pos ht).2.1
    have hm := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) P)
    exact_mod_cast (show 4*(k.val:ℝ) ≤ P by linarith)
  have hn : near (k.val : ℝ) k := (near_integer k k (by omega)).mpr (Or.inl rfl)
  have hs := one_mass (phase N (sourceMarked F).card) (near k.val) k hn
  rw [at_grid _ _ he] at hs
  have hsum := total_loss V U F k.val
  rw [symmetric_event V U F (by omega) ht _ (fun z => by unfold near; rw [fold_mirror])] at hsum
  have hx := single_le_sum (f := loss P U F k.val) (fun _ _ => measureProb_nonneg _ _)
    (mem_univ x)
  exact le_antisymm (by linarith) (measureProb_nonneg _ _)

/-- The statement is about the actual conditional amplitudes, including
their complex phases. Outside the two selected labels they vanish. -/
theorem supported (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N)
    (k : Fin P) (he : (P:ℝ)*phase N (sourceMarked F).card = k.val) (x : Fin N) (z : Fin P)
    (hi : 2*k.val < P) (hz : z ≠ k) (hm : z ≠ mirror k) :
    post P U F x z = 0 := by
  have ht' := post_error (P := P) U F k.val x
  rw [loss_zero V U F hP ht k he x, zero_div] at ht'
  have hmem : z ∈ outside P k.val := by
    rw [outside, mem_filter, near_integer k _ hi]
    exact ⟨mem_univ _, not_or.mpr ⟨hz, hm⟩⟩
  have hh := single_le_sum (f := fun y => ‖post P U F x y‖^2)
    (fun _ _ => sq_nonneg _) hmem
  exact norm_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
    (le_antisymm (hh.trans_eq ht') (sq_nonneg _)))

end Qatlib.Papers.QCounting98.MainResults.Conditional
