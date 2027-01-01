/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.ZeroLabel
public import Qatlib.Papers.QCounting98.MainResults.Count.Discard
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Actual
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The search-register slice and the missing normalization in the second displayed state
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

/-- The unnormalized clock state selected by observing address `x` at Step 3. -/
def wave (P : ℕ) (U : Preparation N) (F : Fin N → Bool) (x : Fin N) : QState (Fin P) :=
  fun m => beforeFourier P U.gate U.index F (m,x)

/-- The actual probability of the data outcome `x`. -/
def weight (P : ℕ) (U : Preparation N) (F : Fin N → Bool) (x : Fin N) :=
  ∑ m, ‖wave P U F x m‖ ^ 2

/-- The good mass of the initial uniform superposition. -/
theorem initial (U : Preparation N) (F : Fin N → Bool) :
    MeasureProb (preparedAAState U.gate U.index) (sourceMarked F) =
      ((sourceMarked F).card : ℝ)/N := by
  rw [show preparedAAState U.gate U.index = Uniform (Fin N) from U.prepares]
  simp only [MeasureProb, BornProb, Uniform, Fintype.card_fin, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- In the notation of Theorem 1, the factor before either coefficient
in the display for `Ψ₁` on p. 8 is `1/(√P √N)`. This also gives the
sine profile in (9) before its branch-dependent renormalization. -/
theorem profile (U : Preparation N) (F : Fin N → Bool)
    (ht : 2 * (sourceMarked F).card ≤ N) (hp : 0 < (sourceMarked F).card)
    (x : Fin N) (m : Fin P) :
    let θ := pi * phase N (sourceMarked F).card
    let α := (2*(m.val:ℝ)+1)*θ
    wave P U F x m = (sqrt P : ℂ)⁻¹ *
      (if x ∈ sourceMarked F then (sin α / sin θ : ℝ) else cos α / cos θ) * (sqrt N : ℂ)⁻¹ := by
  intro θ α
  have hl : 0 < θ := mul_pos Real.pi_pos (phase_pos hp ht)
  have hu : θ < pi/2 := by
    unfold θ
    nlinarith [Real.pi_pos, (phase_range U.pos ht).2.1]
  have ha := (initial U F).trans (phase_probability U.pos ht).symm
  have hg := (prepared_aa_actual_circuit _ U.index (sourceMarked F) m.val U.unitary).2.2.2
  have hs := prepared_aa_actual_rotation _ U.index (sourceMarked F) θ m.val U.unitary hl hu ha
  rw [wave, beforeFourier, power_block, ← hg, hs, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.sub_apply, collapse_apply, show preparedAAState U.gate U.index = Uniform (Fin N)
      from U.prepares]
  by_cases hx : x ∈ sourceMarked F <;>
    simp [hx, Uniform, mul_assoc, α]

end Qatlib.Papers.QCounting98.MainResults.Conditional
