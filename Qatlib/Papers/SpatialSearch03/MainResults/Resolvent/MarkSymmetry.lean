/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SumRule
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FirstBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Independence of the complex readout from the marked position

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable (γ : ℝ) (w : V n d)
open scoped Classical

/-- The eigenbasis labels may change with the mark, but the set of visible
energies is determined by the same scalar equation at every position. -/
def visibleSpectrum := (visibleLevels γ w).image (level γ w)

theorem mem_visibleSpectrum (E : ℝ) :
    E ∈ visibleSpectrum γ w ↔
      (∀ m : V n d, γ * energy m ≠ E) ∧ secular γ n d E = 1 := by
  rw [visibleSpectrum,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h := (mem_filter.mp hi).2
    exact ⟨h,level_root γ w i h⟩
  · rintro ⟨hp,hf⟩
    obtain ⟨i,hi⟩ := root_level γ w hp hf
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi];exact hp⟩,hi⟩

theorem spectrum_sum (t : ℝ) :
    signal γ w t = (-(Real.sqrt ((n:ℝ)^d))⁻¹ : ℝ) *
      ∑ E ∈ visibleSpectrum γ w, phase E t *
        (((E * deriv (secular γ n d) E)⁻¹ : ℝ) : ℂ) := by
  rw [secular_signal,visibleSpectrum,sum_image]
  · rfl
  · intro i hi j _ h
    exact simple_level γ w (mem_filter.mp hi).2 h.symm

/-- In particular, choosing the amplification angle from the success
probability at the reference vertex requires no knowledge of the mark. -/
theorem signal_independent (v : V n d) (t : ℝ) :
    signal γ w t = signal γ v t := by
  have he : visibleSpectrum γ w = visibleSpectrum γ v := by
    ext E
    rw [mem_visibleSpectrum,mem_visibleSpectrum]
  rw [spectrum_sum,spectrum_sum,he]

theorem success_independent (v : V n d) (t : ℝ) :
    success γ w t = success γ v t := by
  rw [success,success,signal_independent γ w v]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
