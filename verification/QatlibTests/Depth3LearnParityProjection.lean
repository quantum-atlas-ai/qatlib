/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Depth3Learn26.MainResults.ParityProjection
import Mathlib.Tactic.NormNum

/-!
# Parity projection consumer tests

A computational one-qubit basis state exercises the Hadamard interface. In parity
coordinates, a unit vector with masses `9/25` and `16/25` tests nonzero projections,
thresholds, and an estimate with a nonzero complex coefficient error.
-/

set_option warningAsError true

open scoped BigOperators InnerProductSpace
open Qatlib.Papers.Depth3Learn26.MainResults
open Qatlib.Papers.Depth3Learn26.MainResults

namespace QatlibTests.Depth3LearnParityProjection

/-- A two-coordinate unit state with distinct positive coordinate masses. -/
noncomputable def input : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun i => if i then (4 / 5 : ℂ) * Complex.I else 3 / 5)

/-- A unit comparator on the larger coordinate. -/
noncomputable def comparator : EuclideanSpace ℂ Bool := EuclideanSpace.single true 1

/-- An imperfect estimate of the larger coordinate, with zero amplitude outside its support. -/
noncomputable def estimate : EuclideanSpace ℂ Bool :=
  EuclideanSpace.single true ((3 / 4 : ℂ) * Complex.I)

/-- The larger coefficient has positive mass above one half. -/
private theorem mass_true : ‖input true‖ ^ 2 = 16 / 25 := by
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [input, PiLp.toLp_apply, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im]

/-- The smaller coefficient is positive and remains below the truncation threshold. -/
private theorem mass_false : ‖input false‖ ^ 2 = 9 / 25 := by
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [input, PiLp.toLp_apply, Complex.normSq_apply, Complex.div_re, Complex.div_im]

/-- The two coordinate masses sum to one. -/
private theorem input_norm : ‖input‖ = 1 := by
  have h : ‖input‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, mass_false, mass_true]
    norm_num
  apply le_antisymm
  · exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using h.le)
  · exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by simpa using h.ge)

/-- A projection retaining the larger coordinate is nonzero. -/
private theorem retain_ne_zero : retain {true} input ≠ 0 := by
  intro h
  have hz : input true = 0 := by
    simpa [retain] using congrArg (fun w : EuclideanSpace ℂ Bool => w true) h
  have hm := mass_true
  norm_num [hz] at hm

example :
    let ψ : QVec 1 := fun x => if x 0 then 0 else 1
    ‖parityCoordinates ψ‖ ^ 2 = qNormSq ψ := by
  intro ψ
  exact (parity_coordinates_isometric ψ ψ).2

example : ‖⟪unitDirection (retain {true} input), input⟫_ℂ‖ ^ 2 = 16 / 25 := by
  rw [projection_fidelity {true} input retain_ne_zero, Finset.sum_singleton, mass_true]

example : ∃ T : Finset Bool, (T.card : ℝ) ≤ 2 ∧
    ‖⟪comparator, input - retain T input⟫_ℂ‖ ^ 2 < 1 / 16 ∧
    ‖⟪comparator, input⟫_ℂ‖ ^ 2 - 2 * Real.sqrt (1 / 16) ≤
      ‖⟪unitDirection (retain T input), input⟫_ℂ‖ ^ 2 := by
  have hv : ‖comparator‖ = 1 := by simp [comparator]
  obtain ⟨T, hc, _, _, _, h⟩ := exists_sparse_projection_of_residual_progress
    input input_norm {comparator} (fun v hv' => (Set.mem_singleton_iff.mp hv').symm ▸ hv)
    (μ := 1 / 2) (ε := 1 / 16) (by norm_num) ⟨true, by rw [mass_true]; norm_num⟩ (by
      intro T v hv' hr
      have he : v = comparator := Set.mem_singleton_iff.mp hv'
      subst v
      refine ⟨true, ?_, by rw [mass_true]; norm_num⟩
      intro hi
      have hzero : ⟪comparator, input - retain T input⟫_ℂ = 0 := by
        simp [comparator, retain, hi, EuclideanSpace.inner_single_left]
      norm_num [hzero] at hr)
  exact ⟨T, by simpa using hc, h comparator (Set.mem_singleton _)⟩

example :
    16 / 25 - ‖retain {true} input - estimate‖ ^ 2 ≤
      ‖⟪unitDirection estimate, input⟫_ℂ‖ ^ 2 := by
  have hb : estimate ≠ 0 := by
    intro h
    have hz := congrArg (fun w : EuclideanSpace ℂ Bool => (w true).im) h
    norm_num [estimate, Complex.mul_im, Complex.div_re, Complex.div_im] at hz
  have hs : ∀ i ∉ ({true} : Finset Bool), estimate i = 0 := by
    intro i hi
    cases i <;> simp_all [estimate]
  simpa only [Finset.sum_singleton, mass_true] using
    fidelity_ge_projection_mass_sub_sq_error {true} input estimate hb hs

example : ∃ A : Finset Bool, A.card ≤ 2 ∧
    ‖⟪input, input⟫_ℂ‖ ^ 2 - 4 / 5 ≤ ∑ i ∈ A, ‖input i‖ ^ 2 := by
  obtain ⟨A, _, hcard, hmass, _, _, _⟩ := exists_threshold_support input input input_norm
    Finset.univ (by simp) (K := 2) (by decide) (by decide) (ε := 4 / 5) (by norm_num)
  exact ⟨A, hcard, hmass⟩

example : ∃ A : Finset Bool, A.card ≤ 2 ∧ ∀ Y : Finset Bool, A ⊆ Y → retain Y input ≠ 0 →
    ‖⟪input, input⟫_ℂ‖ ^ 2 - 4 / 5 ≤ ‖⟪unitDirection (retain Y input), input⟫_ℂ‖ ^ 2 := by
  obtain ⟨A, _, hcard, h⟩ := sparse_projection_fidelity input input input_norm
    Finset.univ (by simp) (K := 2) (by decide) (by decide) (ε := 4 / 5) (by norm_num)
  exact ⟨A, hcard, h⟩

end QatlibTests.Depth3LearnParityProjection
