/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Basic
public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Approximate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Admissible integer readout in Basic Approx_Count
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


variable {ε : ℝ} {d : (m : ℕ) → Fin m → ℤ}

theorem small_window (S : Finset (Fin N)) (ht : 0 < S.card)
    (e : 0 < ε) (u : ε ≤ 1) (hm : 2 ≤ M)
    (h : 8*pi*sqrt N ≤ ε*M*sqrt S.card) :
    nextCor4Window M 1 N S.card < tolerance ε S.card / 3 := by
  have hx := majorant (N:=N) (t:=S.card) M 1 (Nat.cast_nonneg S.card)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hg : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hb : unit N M 1 ≤ ε * sqrt S.card / 8 := by
    unfold unit
    rw [div_le_div_iff₀ hg (by norm_num : (0:ℝ) < 8),Nat.cast_one]
    linarith only [h]
  have h₁ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * sqrt S.card)
  have h₂ := pow_le_pow_left₀ (unit_nonnegative N M 1) hb 2
  have hv : ε^2 * S.card ≤ ε * S.card := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [e,u]
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) S.card)
  rw [div_pow,mul_pow,hs] at h₂
  have h₃ : 2 * sqrt S.card * (ε * sqrt S.card / 8) = ε*S.card/4 := by
    rw [show 2 * sqrt S.card * (ε * sqrt S.card / 8) =
      ε*(sqrt S.card)^2 /4 by ring,hs]
  rw [h₃] at h₁
  have hl : ε*S.card ≤ tolerance ε S.card := le_max_right _ _
  linarith only [hx,h₁,h₂,hv,hl,show 0 < ε*S.card by positivity]

def finalChance (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (ω : History N) :=
  probability hN S (relative ε S.card) (decode d _ (Basic.final_valid e u ω))

theorem final_chance_bound (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card)
    (e : 0 < ε) (u : ε ≤ 1) (hd : permissible N d) (ω : History N)
    (h : 8*pi*sqrt N ≤ ε*basicApproxCountFinalM ε (basicApproxCountStop N ω)*sqrt S.card) :
    8/pi^2 ≤ finalChance hN S e u d ω := by
  have hm := Basic.final_valid e u ω
  have hh := small_window S ht e u hm h
  rw [finalChance,terminal]
  have hn : 8/pi^2 ≤ chance (counting hN S hm) (close N _ 1 S.card) :=
    (Readout.theorem13 hN S (lt_of_lt_of_le (by decide : 0 < 2) hm)).1
  exact hn.trans (subevent _ fun x hx => rounding e hd x (lt_of_le_of_lt hx hh))

theorem final_empty (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1) (hd : permissible N d)
    (ω : History N) : finalChance hN ∅ e u d ω = 1 := by
  rw [finalChance,terminal]
  refine certain_on_support _ _ fun z hz => ?_
  have he : d _ z = (↑(∅ : Finset (Fin N)).card : ℤ) := by
    apply force_exact hd
    rw [card_empty,Nat.cast_zero]
    exact estimate_zero N (empty_label hN (Basic.final_valid e u ω) z hz)
  simp [relative,he]

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
