/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Conditional.Character
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The empty and full marked sets have different frequencies and different exact labels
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

/-- Within the promise, zero frequency is exactly the empty case. Even
after observing a data label the clock is then the zero ket. -/
theorem empty (U : Preparation N) (F : Fin N → Bool) (hP : 0 < P)
    (ht : (sourceMarked F).card = 0) (x : Fin N) :
    phase N (sourceMarked F).card = 0 ∧ weight P U F x = (N:ℝ)⁻¹ ∧
      post P U F x = Ket ⟨0,hP⟩ := by
  have ha : MeasureProb (preparedAAState U.gate U.index) (sourceMarked F) = 0 := by
    rw [initial, ht, Nat.cast_zero, zero_div]
  refine ⟨by simp [phase, ht], ?_⟩
  have hm : mirror (⟨0,hP⟩ : Fin P) = ⟨0,hP⟩ := by simp [mirror]
  apply Eq.mp (congrArg (fun z => weight P U F x = (N:ℝ)⁻¹ ∧ post P U F x = Ket z) hm)
  apply character hP U F x _ (φ := 0) (by simp)
  funext m
  have hc := (prepared_aa_actual_circuit _ U.index (sourceMarked F) m.val U.unitary).2.2.2
  have he := (prepared_aa_endpoint_states _ U.index (sourceMarked F) m.val U.unitary).1 ha
  rw [wave, beforeFourier, power_block, ← hc, he,
    show preparedAAState U.gate U.index = Uniform (Fin N) from U.prepares]
  simp [Uniform, offGridPhase_apply, mul_comm]

/-- The p. 9 parenthesis also mentions `t=N`, outside the promise. On
every positive even grid this gives a half-turn peak, not the zero peak. -/
theorem full (U : Preparation N) (F : Fin N → Bool) (k : Fin P)
    (hk : 2*k.val = P) (ht : (sourceMarked F).card = N) (x : Fin N) :
    phase N (sourceMarked F).card = 1/2 ∧
      (P:ℝ)*phase N (sourceMarked F).card ≠ 0 ∧
      weight P U F x = (N:ℝ)⁻¹ ∧ post P U F x = Ket k := by
  have hn := U.pos
  have hp : 0 < P := by omega
  have ha : MeasureProb (preparedAAState U.gate U.index) (sourceMarked F) = 1 := by
    rw [initial, ht, div_self (by positivity)]
  have hf : phase N (sourceMarked F).card = 1/2 := by
    rw [phase, ht, div_self (by positivity), Real.sqrt_one, Real.arcsin_one]
    field_simp
  have hm : mirror k = k := by
    apply Fin.ext
    simp only [mirror]
    split <;> omega
  refine ⟨hf, by rw [hf]; positivity, ?_⟩
  apply Eq.mp (congrArg (fun z => weight P U F x = (N:ℝ)⁻¹ ∧ post P U F x = Ket z) hm)
  have hr : (1:ℝ)/2 = k.val / (P:ℝ) := by
    have hs : 2 * (k.val:ℝ) = P := by exact_mod_cast hk
    field_simp
    linarith
  apply character hp U F x k hr
  funext m
  have hc := (prepared_aa_actual_circuit _ U.index (sourceMarked F) m.val U.unitary).2.2.2
  have he := (prepared_aa_endpoint_states _ U.index (sourceMarked F) m.val U.unitary).2 ha
  have hz : offGridPhase P (1/2) m = (sqrt P : ℂ)⁻¹ * (-1 : ℂ) ^ m.val := by
    rw [offGridPhase_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [wave, beforeFourier, power_block, ← hc, he,
    show preparedAAState U.gate U.index = Uniform (Fin N) from U.prepares,
    Pi.smul_apply, Pi.smul_apply, hz]
  simp only [smul_eq_mul, Uniform, Fintype.card_fin]
  ring

end Qatlib.Papers.QCounting98.MainResults.Conditional
