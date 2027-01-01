/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Integer readout times for an unknown initial phase

The two trials on p. 5 of arXiv:quant-ph/9807027v2 differ by a
half-period of the success probability. The exact gap need not be
integral. Here we randomize the second readout between the two adjacent
integers with weights determined by the known rotation angle alone.
This is a discrete extension of the two-trial proposal.

Let `d=2ω` and `k=⌊π/d⌋`. The angular offsets from the antipode
are `-u` and `v`. Weights proportional to `sin v` and `sin u` cancel
the sine component at every initial phase. An exact half-period uses
the lower integer deterministically.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing

open Qatlib.Papers.GroverArbAmp98.MainResults.TwoMeasurements

/-- Smaller of the two integer iteration gaps. -/
def lower (d : ℝ) : ℕ := ⌊Real.pi / d⌋₊

/-- Distance of the lower choice from the desired angular shift. -/
def shortfall (d : ℝ) : ℝ := Real.pi - d * lower d

/-- Probability of using the upper integer. It depends on the frequency
and does not use the unknown means or phase. -/
def upperChance (d : ℝ) : ℝ :=
  let u := shortfall d
  if u = 0 then 0 else Real.sin u / (Real.sin (d - u) + Real.sin u)

/-- Expected value under the two-point choice of a nonnegative integer gap. -/
def mix (d : ℝ) (f : ℕ → ℝ) : ℝ :=
  (1 - upperChance d) * f (lower d) + upperChance d * f (lower d + 1)

variable {d : ℝ}

/-- The desired angular displacement is bracketed by the two choices. -/
theorem offsets (hd : 0 < d) : 0 ≤ shortfall d ∧ shortfall d < d := by
  have hl := (le_div_iff₀ hd).mp
    (Nat.floor_le (show 0 ≤ Real.pi / d by positivity))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (Real.pi / d))
  unfold shortfall lower
  constructor <;> linarith

/-- An integral half-period is recovered exactly, including the endpoint `d=π`. -/
theorem exact_gap (hd : 0 < d) (k : ℕ) (hk : Real.pi / d = k) (f : ℕ → ℝ) :
    lower d = k ∧ upperChance d = 0 ∧ mix d f = f k := by
  have hl : lower d = k := by rw [lower, hk, Nat.floor_natCast]
  have hu : shortfall d = 0 := by
    rw [shortfall, hl, ← hk, mul_div_cancel₀ _ hd.ne', sub_self]
  have hp : upperChance d = 0 := by simp [upperChance, hu]
  exact ⟨hl,hp, by simp [mix, hp, hl]⟩

private theorem weights (hd : 0 < d) (hu : d ≤ Real.pi) (h : shortfall d ≠ 0) :
    0 < Real.sin (d - shortfall d) ∧ 0 < Real.sin (shortfall d) := by
  obtain ⟨ha,hb⟩ := offsets hd
  have hc := lt_of_le_of_ne ha (Ne.symm h)
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi hc (hb.trans_le hu)⟩

/-- The randomization is a probability for the whole source range. -/
theorem chance_mem (hd : 0 < d) (hu : d ≤ Real.pi) :
    upperChance d ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : shortfall d = 0
  · simp [upperChance, h]
  obtain ⟨hv,hw⟩ := weights hd hu h
  simp only [upperChance, h, ↓reduceIte, Set.mem_Icc]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem sine_identity (θ u v : ℝ) :
    Real.sin v * Real.cos (θ + (Real.pi - u)) +
      Real.sin u * Real.cos (θ + (Real.pi + v)) = -Real.sin (u + v) * Real.cos θ := by
  rw [show θ + (Real.pi - u) = θ - u + Real.pi by ring,
    show θ + (Real.pi + v) = θ + v + Real.pi by ring,
    Real.cos_add_pi, Real.cos_add_pi, Real.cos_sub, Real.cos_add, Real.sin_add]
  ring

/-- Residual contrast of the randomized second phase relative to the
first, with a full inversion at every integral half-period. -/
def contrast (d : ℝ) : ℝ :=
  let u := shortfall d
  if u = 0 then 1 else Real.sin d / (Real.sin (d - u) + Real.sin u)

/-- The randomized second cosine has the opposite sign from the first.
The multiplier is independent of the initial phase. -/
theorem opposite (hd : 0 < d) (hu : d ≤ Real.pi) :
    0 ≤ contrast d ∧ ∀ θ : ℝ,
      mix d (fun k => Real.cos (θ + d * k)) = -contrast d * Real.cos θ := by
  have h1 : d * lower d = Real.pi - shortfall d := by unfold shortfall; ring
  by_cases h : shortfall d = 0
  · simp only [contrast, h, ↓reduceIte]
    refine ⟨zero_le_one, fun θ => ?_⟩
    simp [mix, upperChance, h, h1, Real.cos_add_pi]
  obtain ⟨h₁,h₂⟩ := weights hd hu h
  let u := shortfall d
  let v := d - u
  let Z := Real.sin v + Real.sin u
  have hZ : 0 < Z := add_pos h₁ h₂
  have hs : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd.le hu
  simp only [contrast, h, ↓reduceIte]
  refine ⟨div_nonneg hs hZ.le, fun θ => ?_⟩
  have hp : upperChance d = Real.sin u / Z := by simp [upperChance, h, u, Z, v]
  have hq : 1 - upperChance d = Real.sin v / Z := by
    rw [hp, sub_eq_iff_eq_add, ← add_div]
    exact (div_self hZ.ne').symm
  have h2 : d * ((lower d + 1 : ℕ) : ℝ) = Real.pi + v := by
    rw [Nat.cast_add, Nat.cast_one]
    unfold v u
    linarith
  rw [mix, hq, hp, h1, h2]
  have hi := sine_identity θ u v
  rw [show u + v = d by unfold v; ring] at hi
  change Real.sin v / Z * Real.cos (θ + (Real.pi - u)) +
    Real.sin u / Z * Real.cos (θ + (Real.pi + v)) = _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hi]
  change _ = -(Real.sin d / Z) * Real.cos θ
  ring

/-- Either the first measurement or the independent randomized second
measurement has expected success at least the mean, for every initial phase. -/
theorem unknown_phase (hd : 0 < d) (hu : d ≤ Real.pi) (A D θ : ℝ) :
    A ≤ max (successAt A D θ) (mix d (fun k => successAt A D (θ + d * k))) := by
  let ρ := contrast d
  obtain ⟨hr,hρ⟩ := opposite hd hu
  change 0 ≤ ρ at hr
  change ∀ θ, _ = -ρ * Real.cos θ at hρ
  have he : mix d (fun k => successAt A D (θ + d * k)) = A + ρ * (D * Real.cos θ) := by
    have h := hρ θ
    unfold mix at h ⊢
    unfold successAt
    linarith only [congrArg (fun t : ℝ => D * t) h]
  rw [he, successAt]
  rcases le_total (D * Real.cos θ) 0 with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (le_add_of_nonneg_right (mul_nonneg hr h))

/-- Probability of choosing the first time if only one of the three
possible circuits will be run. -/
def firstChance (d : ℝ) : ℝ := contrast d / (1 + contrast d)

/-- The outer random choice is a valid Bernoulli parameter. -/
theorem first_mem (hd : 0 < d) (hu : d ≤ Real.pi) :
    firstChance d ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := (opposite hd hu).1
  unfold firstChance
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- An alternative using only one preparation chooses a time in the
support `{0, lower d, lower d + 1}` relative to a fixed starting time. -/
def choose (d : ℝ) (f : ℕ → ℝ) : ℝ :=
  firstChance d * f 0 + (1 - firstChance d) * mix d f

/-- The two random choices reproduce the baseline exactly. The identity
holds for each initial phase individually. -/
theorem choose_baseline (hd : 0 < d) (hu : d ≤ Real.pi) (A D θ : ℝ) :
    choose d (fun k => successAt A D (θ + d * k)) = A := by
  obtain ⟨hr, hc⟩ := opposite hd hu
  have he : mix d (fun k => successAt A D (θ + d * k)) =
      A + contrast d * (D * Real.cos θ) := by
    have h := hc θ
    unfold mix at h ⊢
    unfold successAt
    linarith only [congrArg (fun t : ℝ => D * t) h]
  rw [choose, he, Nat.cast_zero, mul_zero, add_zero, successAt, firstChance]
  field_simp
  ring

end Qatlib.Papers.GroverArbAmp98.MainResults.IntegerSpacing
