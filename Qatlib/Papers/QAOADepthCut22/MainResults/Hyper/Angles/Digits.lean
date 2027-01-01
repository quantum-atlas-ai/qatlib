/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Sine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Rounding both angles and the coefficient of the same maximizer

The input angles in the data file are displayed at finite precision.
These bounds concern one exact optimizing pair that rounds to those
entries.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Real Sampling
namespace Shape

/-- A four-decimal number specified by its integer digits. -/
def rounded (t : ℝ) (n : ℕ) : Prop := ⌊10000*t+1/2⌋₊ = n

/-- Left endpoint of the rounding cell. -/
def low (n : ℕ) := ((n:ℝ)-1/2)/10000

/-- Right endpoint of the rounding cell. -/
def high (n : ℕ) := ((n:ℝ)+1/2)/10000

/-- Convert a pair of real inequalities to the decimal rounding rule. -/
theorem cell {n : ℕ} {t : ℝ} (hl : low n ≤ t) (hu : t < high n) : rounded t n := by
  unfold low at hl
  unfold high at hu
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith,by linarith⟩

private theorem small {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : x ∈ Set.Ioc (-(π/2)) (π/2) :=
  ⟨lt_of_lt_of_le (neg_neg_of_pos pi_div_two_pos) hx,
    hy.trans (by linarith only [Real.two_le_pi])⟩

namespace Bracket

variable {F : Shape} {l u z : ℝ} (B : F.Bracket l u) (h : F.Valid) (hz : z ∈ Set.Icc l u)
include B h hz

/-- The exact global maximizer has the displayed phase digits. -/
theorem phase_digits {n : ℕ} (h₁ : (2 * low n)^2 ≤ F.T l)
    (h₂ : F.T u < (2 * high n)^2) : rounded (F.phase z) n := by
  have hp : 0 < high n := by unfold high;positivity
  have hl := Real.le_sqrt_of_sq_le (h₁.trans (B.T_mono h
    (Set.left_mem_Icc.mpr B.ordered) hz hz.1))
  have hu := (Real.sqrt_lt' (by positivity : 0 < 2 * high n)).mpr
    ((B.T_mono h hz (Set.right_mem_Icc.mpr B.ordered) hz.2).trans_lt h₂)
  unfold phase
  exact cell (by linarith only [hl]) (by linarith only [hu])

/-- Verify the reported mixer angle via rational sine tests at the
endpoints of its rounding cell. -/
theorem mixer_digits {n : ℕ} (h₀ : 0 ≤ 2 * low n) (h₁ : 2 * high n ≤ 1)
    (h₂ : (sine (2 * low n) + err)^2 ≤ F.X u)
    (h₃ : 0 < sine (2 * high n) - err)
    (h₄ : F.X l < (sine (2 * high n) - err)^2) : rounded (F.mixer z) n := by
  have ho : 2 * low n ≤ 2 * high n := by unfold low high;linarith
  have h₅ : F.X u ≤ F.X z := div_le_div_of_nonneg_right
    (B.antitone h hz (Set.right_mem_Icc.mpr B.ordered) hz.2) F.q_pos.le
  have h₆ : F.X z ≤ F.X l := div_le_div_of_nonneg_right
    (B.antitone h (Set.left_mem_Icc.mpr B.ordered) hz hz.1) F.q_pos.le
  have hl : 2 * low n ≤ Real.arcsin (Real.sqrt (F.X z)) := by
    apply (Real.le_arcsin_iff_sin_le' (small h₀ (ho.trans h₁))).mpr
    have ha : |2*low n| ≤ 1 := by rw [abs_of_nonneg h₀];exact ho.trans h₁
    exact (sine_bound ha).2.trans (Real.le_sqrt_of_sq_le (h₂.trans h₅))
  have hu : Real.arcsin (Real.sqrt (F.X z)) < 2 * high n := by
    apply (Real.arcsin_lt_iff_lt_sin' (small (h₀.trans ho) h₁)).mpr
    have ha : |2*high n| ≤ 1 := by rw [abs_of_nonneg (h₀.trans ho)];exact h₁
    exact ((Real.sqrt_lt' h₃).mpr (h₆.trans_lt h₄)).trans_le (sine_bound ha).1
  unfold mixer
  exact cell (by linarith only [hl]) (by linarith only [hu])

end Bracket

/-- The score and both radian entries refer to one global maximizer. -/
def Entry (k n g b : ℕ) [NeZero k] : Prop :=
  ∃ β γ : ℝ,
    (infiniteValue k (Message.OneLayer.angle β) (Message.OneLayer.angle γ)).re = best k 1 ∧
    (∀ β' γ' : Fin 1 → ℝ, (infiniteValue k β' γ').re ≤ best k 1) ∧
    rounded (best k 1) n ∧ rounded γ g ∧ rounded β b

/-- The interval and the rounding tests can be joined at the same
root of the stationarity equation. -/
theorem entry {F : Shape} [NeZero F.k] {l u x y : ℝ} {n g b : ℕ}
    (hv : F.Verified l u x y) (hl : low n ≤ x) (hu : y ≤ high n)
    (hγ : ∀ z ∈ Set.Icc l u, rounded (F.phase z) g)
    (hβ : ∀ z ∈ Set.Icc l u, rounded (F.mixer z) b) :
    Entry F.k n g b := by
  obtain ⟨z,hz,_,hmax,hv,hb,h₁,h₂⟩ := hv
  refine ⟨F.mixer z,F.phase z,hv.trans hb.symm,?_,
    cell (hl.trans h₁) (h₂.trans_le hu),hγ z hz,hβ z hz⟩
  intro β γ
  have he (x : Fin 1 → ℝ) : Message.OneLayer.angle (x 0) = x := by
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  have hm := hmax.2 (Set.mem_range_self (β 0,γ 0))
  change F.value (β 0) (γ 0) ≤ F.optimum z at hm
  rwa [value,he,he,← hb] at hm

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
