/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Support
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Resolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All positive-mass preliminary records at full marking in Appendix A
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined

variable {N M k : ℕ}

/-- Independent labels of the capped doubling loop, including the
unused draws after stopping. -/
abbrev History (N : ℕ) :=
  (l : Fin (basicApproxCountLoopCap N)) → Fin (2 * 2^l.val)

/-- Complement counting resolution with k = 21 and c = 8πk on page 30. -/
def complementGrid (ε : ℝ) := ⌈8 * pi * 21 / sqrt ε⌉₊

theorem complement_two {ε : ℝ} (h : 0 < ε) (hu : ε ≤ 1) :
    2 ≤ complementGrid ε := by
  have he : 0 < sqrt ε := Real.sqrt_pos.mpr h
  have he' : sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hu
  have hgt : 1 < ⌈8 * pi * 21 / sqrt ε⌉₊ := by
    rw [Nat.lt_ceil]
    push_cast
    apply (lt_div_iff₀ he).mpr
    linarith only [Real.pi_gt_three, he']
  exact hgt

theorem loop_pos (hN : 0 < N) : 0 < basicApproxCountLoopCap N := by
  have h := basicApproxCountLoopCap_power N hN
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,pow_zero] at h
  linarith

theorem first_positive (hN : 0 < N) (ω : History N)
    (hω : 0 < basicApproxCountPrefixWeight hN univ ω) :
    basicApproxCountObserved N ω ⟨0,loop_pos hN⟩ ≠ 0 := by
  let i : Fin (basicApproxCountLoopCap N) := ⟨0,loop_pos hN⟩
  have hl : 0 < (basicApproxCountLoopLaw hN univ i).prob (ω i) := by
    refine lt_of_le_of_ne ((basicApproxCountLoopLaw hN univ i).nonneg _) ?_
    intro h
    have hz : basicApproxCountPrefixWeight hN univ ω = 0 := by
      unfold basicApproxCountPrefixWeight
      exact prod_eq_zero (mem_univ i) h.symm
    exact hω.ne' hz
  have h : aeEstimate (2 * 2^i.val) (ω i) = 1 :=
    full_even hN (by dsimp [i]; decide) (dvd_mul_right _ _) (ω i) hl
  change (N:ℝ) * aeEstimate (2 * 2^i.val) (ω i) ≠ 0
  rw [h,mul_one]
  positivity

theorem first_stop (hN : 0 < N) (ω : History N)
    (hω : 0 < basicApproxCountPrefixWeight hN univ ω) :
    basicApproxCountStop N ω = 1 := by
  have hh := first_positive hN ω hω
  unfold basicApproxCountStop
  split
  · rename_i k hk
    by_cases hz : k.val = 0
    · simp [hz]
    exfalso
    have hc := (Fin.mem_find?_iff.mp hk).2 ⟨0,loop_pos hN⟩ (by apply Fin.mk_lt_mk.mpr; omega)
    exact hh (by simpa using! hc)
  · rename_i hn
    exact (hh (by simpa using! (Fin.find?_eq_none_iff.mp hn) ⟨0,loop_pos hN⟩)).elim

theorem first_parameter (hN : 0 < N) (ω : History N)
    (hω : 0 < basicApproxCountPrefixWeight hN univ ω) : nextApproxCountL1 ω = 57 := by
  rw [nextApproxCountL1, first_stop hN ω hω, first_ceiling]

theorem second_parameter (hN : 0 < N) (ε : ℝ) (hM : 2 ≤ M)
    (x y : Fin M) (hx : 0 < mass hN ∅ hM x) (hy : 0 < mass hN ∅ hM y) :
    nextApproxCountL2 ε N (estimate N x) (estimate N y) = 1 := by
  rw [estimate_zero _ (empty_label _ _ _ hx), estimate_zero _ (empty_label _ _ _ hy)]
  exact no_complement _ _

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
