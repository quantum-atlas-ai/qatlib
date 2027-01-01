/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Integral
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The exact reflected peaks have equal half mass in each measured branch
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

/-- At a positive integral frequency the conditional clock is supported on
two distinct labels, each of amplitude modulus `1/√2`. -/
theorem paired (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (hP : 4 ≤ P) (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card)
    (k : Fin P) (he : (P:ℝ)*phase N (sourceMarked F).card = k.val) (x : Fin N) :
    let q := post P U F x
    k ≠ mirror k ∧ q = q k • Ket k + q (mirror k) • Ket (mirror k) ∧
      ‖q k‖ = 1/sqrt 2 ∧ ‖q (mirror k)‖ = 1/sqrt 2 := by
  intro q
  have hk : 0 < k.val := by
    have hh : (0:ℝ) < k.val := he ▸ mul_pos (Nat.cast_pos.mpr V.pos) (phase_pos hp ht)
    exact_mod_cast hh
  have hi : 2*k.val < P := by
    have hh : 4*k.val ≤ P := by
      have hu := mul_le_mul_of_nonneg_left (phase_range U.pos ht).2.1
        (Nat.cast_nonneg (α := ℝ) P)
      exact_mod_cast (show 4*(k.val:ℝ) ≤ P by linarith)
    omega
  have hne : k ≠ mirror k := by
    intro hh
    have hv := congrArg Fin.val hh
    simp only [mirror, ite_eq_right hk.ne'] at hv
    omega
  have hx : ∀ z, z ≠ k → z ≠ mirror k → q z = 0 :=
    fun z => supported V U F hP ht k he x z hi
  have hw := (each V U F hP ht hp x).1
  have hs : (∑ z ∈ ({k, mirror k} : Finset (Fin P)), ‖q z‖^2) = 1 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) (norm_post V.pos U F x hw)
    intro z _ hz
    simp only [mem_insert, mem_singleton, not_or] at hz
    simp [hx z hz.1 hz.2]
  have hc : ‖q (mirror k)‖ = ‖q k‖ := by
    unfold q
    rw [← conjugate U F ht hp, Complex.norm_conj]
  rw [sum_pair hne, hc] at hs
  have hm : ‖q k‖ = 1 / sqrt 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  refine ⟨hne, ?_, hm, hc.trans hm⟩
  funext z
  by_cases hz : z = k
  · subst z
    simp [Qatlib.Foundations.PureStateMath.Ket, hne]
  by_cases hm : z = mirror k
  · subst z
    simp [Qatlib.Foundations.PureStateMath.Ket, Ne.symm hne]
  simp [Qatlib.Foundations.PureStateMath.Ket, hz, hm, hx z hz hm]

end Qatlib.Papers.QCounting98.MainResults.Conditional
