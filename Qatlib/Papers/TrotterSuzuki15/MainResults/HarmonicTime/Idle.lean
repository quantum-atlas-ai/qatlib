/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Rates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit zero-block regime for the recursive simulation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
open Trajectory
variable {p : ℕ}

/-- The low-mode target differs from the identity by at most
time times the largest occupied eigenvalue on the unit ball. -/
theorem idle (ht : 0 ≤ t) {v : Fock.State} (hv : Fock.Low (m+1) v) (hn : ‖v‖ ≤ 1) :
    ‖Fock.target t v - v‖ ≤ ((m:ℝ)+1/2)*t := by
  let c := ((m:ℝ)+1/2)*t
  have hc : 0 ≤ c := by unfold c;positivity
  calc
    _ ≤ ‖c • v‖ := by
      apply lp.norm_mono (by norm_num)
      intro j
      have hx := Fock.target_apply t v j
      change ‖Fock.target t v j - v j‖ ≤ ‖c • v j‖
      rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      by_cases hj : m+1 ≤ j
      · simp only [hv j hj,mul_zero,sub_zero,norm_zero,le_refl]
      have hle : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m by omega)
      have he : (t:ℂ)*(-Complex.I*((j:ℂ)+1/2)) =
          Complex.I * (((-(((j:ℝ)+1/2)*t)):ℝ):ℂ) := by push_cast; ring
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(((j:ℝ)+1/2)*t))
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
      rw [he,← sub_one_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
        (add_le_add_left hle _) ht)) (norm_nonneg _)
    _ ≤ c := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc hn

/-- Use the unmodified recursive list at high precision. When
the target itself is within tolerance of the identity the empty
list is also a signed word, so no block need be charged. -/
def addressed (p m : ℕ) (t ε : ℝ) :=
  if ε ≤ ((m:ℝ)+3)*t then Fock.physical p m t ε else []

/-- For all precisions the extension uses either precisely the
prescribed list, with (14) many blocks, or no pulses. -/
theorem instructions (p m : ℕ) (ht : 0 ≤ t) (he : 0 < ε) :
    let w := addressed p m t ε
    (w = [] ∨ (w = Fock.physical p m t ε ∧
      w.length = Fock.steps p m t ε * (4*5^(p-1)))) ∧
    (∀ g ∈ w, ∃! U : ℝ → Fock.Gate, Fock.Evolves g.1 U) := by
  unfold addressed
  dsimp only
  split_ifs with h
  · have hp : 0 < t := by
      rcases ht.eq_or_lt with rfl|h'
      · simp only [mul_zero] at h
        exact (he.not_ge h).elim
      exact h'
    have hr := Fock.steps_positive p m hp he h
    exact ⟨.inr ⟨rfl,Fock.schedule_length _ _ hr⟩,
      fun g _ => ⟨g.1.pulse,g.1.evolves,fun _ hU => hU.unique⟩⟩
  exact ⟨.inl rfl,by simp⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
