/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier phase windows with bounded disturbance

Phases measured in turns are unchanged by an integer shift. If all the
phases are within five thirty-seconds of a common centre, rotation puts
every term in the right half-plane with real part at least one half.
The projection and the triangle inequality bound the squared magnitude
of a coherent sum in both directions.
-/

@[expose] public section

namespace Qatlib.Concepts.RelaxedPeriods.PhaseWindow

open scoped BigOperators

/-- Complex phase for an angle measured in turns. -/
noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- Turns add by multiplication of the complex phase. -/
theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * ((s : ℂ) + (t : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * (s : ℂ) * Complex.I +
      2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I by ring, Complex.exp_add]

/-- Integer turns contribute the unit phase. -/
theorem phase_int (z : ℤ) : phase z = 1 := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * (z : ℂ) * Complex.I = (z : ℂ) * (2 * Real.pi * Complex.I)
    by ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

/-- Each phase has magnitude one. -/
theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- An angle within five thirty-seconds of a turn has cosine at least
one half. -/
theorem phase_re_ge (t : ℝ) (ht : |t| ≤ 5 / 32) : 1 / 2 ≤ (phase t).re := by
  have hp := Real.pi_pos
  have hang : |2 * Real.pi * t| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ 2 * Real.pi * (5 / 32) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by linarith
  rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs]
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hang

/-- The aligned sum has magnitude between half the number of terms and
the number of terms. -/
theorem phase_sum_bounds {α : Type*} (s : Finset α) (t : α → ℝ) (center : ℝ)
    (h : ∀ a ∈ s, |t a - center| ≤ 5 / 32) :
    (s.card : ℝ) / 2 ≤ ‖∑ a ∈ s, phase (t a)‖ ∧
      ‖∑ a ∈ s, phase (t a)‖ ≤ s.card := by
  have hrot : (∑ a ∈ s, phase (t a - center)) =
      phase (-center) * (∑ a ∈ s, phase (t a)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [sub_eq_add_neg, add_comm, phase_add]
  have hre := Finset.sum_le_sum (s := s)
    (f := fun _ => (1 : ℝ) / 2) (g := fun a => Complex.reAddGroupHom (phase (t a - center)))
    (fun a ha => phase_re_ge _ (h a ha))
  rw [← map_sum, hrot, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hre
  have hn : ‖phase (-center) * (∑ a ∈ s, phase (t a))‖ = ‖∑ a ∈ s, phase (t a)‖ := by
    rw [norm_mul, norm_phase, one_mul]
  refine ⟨hre.trans ((Complex.re_le_norm _).trans_eq hn), ?_⟩
  simpa [norm_phase] using norm_sum_le s (fun a => phase (t a))

/-- The normalized Fourier mass at one frequency of an equal-amplitude fibre.
The register contains `M` basis labels. -/
noncomputable def fibreMass {α : Type*} (s : Finset α) (t : α → ℝ) (M : ℝ) : ℝ :=
  ‖∑ a ∈ s, phase (t a)‖ ^ 2 / (M * s.card)

/-- The phase window implies a per-frequency Born mass bound for a
nonempty fibre and the given Fourier normalization. -/
theorem fibreMass_bounds {α : Type*} (s : Finset α) (t : α → ℝ) (center M : ℝ)
    (hs : s.Nonempty) (hM : 0 < M) (h : ∀ a ∈ s, |t a - center| ≤ 5 / 32) :
    (s.card : ℝ) / (4 * M) ≤ fibreMass s t M ∧ fibreMass s t M ≤ (s.card : ℝ) / M := by
  obtain ⟨hl, hu⟩ := phase_sum_bounds s t center h
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hd : 0 < M * (s.card : ℝ) := mul_pos hM hp
  constructor
  · apply (le_div_iff₀ hd).2
    calc
      _ = ((s.card : ℝ) / 2) ^ 2 := by field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _
  · apply (div_le_iff₀ hd).2
    calc
      _ ≤ (s.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu _
      _ = _ := by field_simp

end Qatlib.Concepts.RelaxedPeriods.PhaseWindow
