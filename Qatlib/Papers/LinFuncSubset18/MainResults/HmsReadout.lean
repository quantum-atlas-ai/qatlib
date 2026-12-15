/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier readout of an HMS oracle fiber

[LinFuncSubset18], §4 first measures the oracle output. In the fiber labelled
by `w`, the position in label `h` is `w + h • s`. The positive-sign Fourier
transform then makes the position readout uniform and leaves the labelled
phase state up to the readout-dependent global phase.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical
open Qatlib.Concepts.QuditTeleport.TeleportCore (norm_stdAddChar)

namespace Qatlib.Papers.LinFuncSubset18.MainResults

/-- The position register consists of the `n` cyclic coordinates of the HMS instance. -/
abbrev Position (q n : ℕ) := Fin n → ZMod q

/-- The modular dot product pairing a Fourier frequency and a position. -/
def pairing {q n : ℕ} (u v : Position q n) : ZMod q :=
  ∑ i, u i * v i

/-- The real normalization of a uniform `N`-element register, viewed as a complex scalar. -/
def uniformAmp (N : ℕ) : ℂ := (Real.sqrt (N : ℝ) : ℂ)⁻¹

/-- The amplitudes in the observed oracle fiber, indexed by position and restricted label. -/
def fiberState {q n : ℕ} [NeZero q] (H : Finset (ZMod q)) (w s : Position q n) :
    Position q n × ↥H → ℂ :=
  fun z => if z.1 = (fun i => w i + (z.2 : ZMod q) * s i) then uniformAmp H.card else 0

/-- Apply the positive-sign Fourier kernel on the position coordinates alone. -/
def positionQft {q n : ℕ} [NeZero q] (H : Finset (ZMod q))
    (ψ : Position q n × ↥H → ℂ) (u : Position q n) (h : ↥H) : ℂ :=
  ∑ v : Position q n, (uniformAmp (q ^ n) * ZMod.stdAddChar (pairing u v)) * ψ (v, h)

/-- At frequency `u`, the reduced label state carries the phase of `(u,h·s)`
and the observed input fiber contributes the same global phase to every label. -/
theorem fiber_qft {q n : ℕ} [NeZero q] (H : Finset (ZMod q)) (w s u : Position q n)
    (h : ↥H) :
    positionQft H (fiberState H w s) u h =
      uniformAmp (q ^ n) * ZMod.stdAddChar (pairing u w) *
        (uniformAmp H.card * ZMod.stdAddChar ((h : ZMod q) * pairing u s)) := by
  let v₀ : Position q n := fun i => w i + (h : ZMod q) * s i
  have hpair : pairing u v₀ = pairing u w + (h : ZMod q) * pairing u s := by
    unfold pairing
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v₀]
    ring
  unfold positionQft
  rw [Fintype.sum_eq_single v₀]
  · have hv₀ : v₀ = (fun i => w i + (h : ZMod q) * s i) := rfl
    rw [fiberState, ite_eq_left hv₀, hpair, ZMod.stdAddChar.map_add_eq_mul]
    ring
  · intro v hv
    simp [fiberState, v₀, hv]

/-- The Born weight of each position outcome is `1/q^n`, with nonempty label set.
The label register is retained when the position is measured. -/
theorem fiber_readout_weight {q n : ℕ} [NeZero q] (H : Finset (ZMod q)) (hn : H.Nonempty)
    (w s u : Position q n) :
    ∑ h : ↥H, Complex.normSq (positionQft H (fiberState H w s) u h) =
      ((q : ℝ) ^ n)⁻¹ := by
  have scale (N : ℕ) : Complex.normSq (uniformAmp N) = (N : ℝ)⁻¹ := by
    rw [uniformAmp, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have char (z : ZMod q) : Complex.normSq (ZMod.stdAddChar z) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_stdAddChar, one_pow]
  simp only [fiber_qft, Complex.normSq_mul, scale, char, mul_one, Nat.cast_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hn' : (H.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hn
  rw [← mul_assoc, mul_comm (H.card : ℝ), mul_assoc, mul_inv_cancel₀ hn', mul_one]

/-- The measured oracle value selects the unique position `w+h·s` in label
`h` when the underlying hiding function is injective, as in §4. -/
theorem measured_fiber {q n : ℕ} [NeZero q] {W : Type*} [DecidableEq W]
    (H : Finset (ZMod q)) (f : Position q n → W) (hf : Function.Injective f)
    (w s v : Position q n) (h : ↥H) :
    (if f (fun i => v i - (h : ZMod q) * s i) = f w
      then uniformAmp (q ^ n) * uniformAmp H.card else 0) =
      uniformAmp (q ^ n) * fiberState H w s (v, h) := by
  have fiber : f (fun i => v i - (h : ZMod q) * s i) = f w ↔
      v = (fun i => w i + (h : ZMod q) * s i) := by
    constructor
    · intro e
      have eqs := hf e
      funext i
      exact sub_eq_iff_eq_add.mp (congrFun eqs i)
    · intro e
      apply congrArg f
      funext i
      show v i - (h : ZMod q) * s i = w i
      rw [congrFun e i, add_sub_cancel_right]
  by_cases hpos : v = (fun i => w i + (h : ZMod q) * s i)
  · simp [fiberState, hpos]
  · have hneg : ¬ f (fun i => v i - (h : ZMod q) * s i) = f w :=
      fun e => hpos (fiber.mp e)
    simp [fiberState, hpos, hneg]

end Qatlib.Papers.LinFuncSubset18.MainResults
