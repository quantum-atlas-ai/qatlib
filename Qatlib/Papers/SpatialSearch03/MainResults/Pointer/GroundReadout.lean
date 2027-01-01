/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Ideal
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Simple
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WeakMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The joint ground and marked outcome in ideal measurements

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

open ThetaSums

/-- The negative energy is an actual measurement label and is below
all other energies of the marked matrix. -/
theorem ground_label (w : V n d) {γ δ : ℝ}
    (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) :
    -δ ∈ labels γ w ∧ ∀ i, -δ ≤ level γ w i := by
  obtain ⟨i,_,hi⟩ := low_at_level γ w hg hd hf
  refine ⟨mem_image.mpr ⟨i,mem_univ i,hi⟩,?_⟩
  intro j
  rcases lt_or_ge (level γ w j) 0 with h|h
  · exact (negative_level γ w hg hd hf j h).ge
  · exact (neg_nonpos.mpr hd.le).trans h

/-- Exact unnormalized amplitude of the two desired outcomes, first
the ground energy of H and then the marked position. -/
theorem ground_readout (w : V n d) {γ δ : ℝ}
    (hg : 0 < γ) (hd : 0 < δ) (hf : secular γ n d (-δ) = 1) :
    project γ w (-δ) (Uniform (V n d)) w =
      ((Real.sqrt ((n:ℝ)^d) * δ * lowMass γ w:ℝ):ℂ) := by
  rw [project,mulVec,dotProduct,lowMass,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change state γ w i w * (if level γ w i = -δ then
    Inner (state γ w i) (Uniform (V n d)) else 0) = _
  rw [low]
  by_cases hi : level γ w i < 0
  · have he := negative_level γ w hg hd hf i hi
    rw [ite_eq_left he,ite_eq_left hi,coefficient,he,neg_mul_neg]
  · have hn : level γ w i ≠ -δ := fun he => hi (he.trans_lt (neg_neg_of_pos hd))
    rw [ite_eq_right hn,ite_eq_right hi,mul_zero,mul_zero,Complex.ofReal_zero]

/-- Even the joint ground branch alone carries at least a quarter
of the best available fixed-walk probability, at every comparison
time and without conditioning on a favorable measurement. -/
theorem perfect_compares (w : V n d) {γ : ℝ} (hg : 0 < γ) (t : ℝ) :
    ∃ E ∈ labels γ w, (∀ i, E ≤ level γ w i) ∧
      success γ w t / 4 ≤ jointWeight γ w E w := by
  obtain ⟨δ,hd,hf⟩ := ground_exists γ n d hg
  obtain ⟨he,hl⟩ := ground_label w hg hd hf
  refine ⟨-δ,he,hl,?_⟩
  rw [jointWeight,BornProb,ground_readout w hg hd hf,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,success]
  have hu : ‖signal γ w t‖ ≤ 2*(Real.sqrt ((n:ℝ)^d)*δ*lowMass γ w) := by
    linarith [signal_upper γ w hg hd hf t,inv_pos.mpr (scale_pos n d)]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hu 2]

/-- The ideal two-measurement procedure succeeds with at least a
quarter of any trial probability. -/
theorem perfect_retains (w : V n d) {γ : ℝ} (hg : 0 < γ) (t : ℝ) :
    success γ w t / 4 ≤ idealOutcome γ w w := by
  obtain ⟨E,he,_,hp⟩ := perfect_compares w hg t
  exact hp.trans (ideal_branch γ w w he)

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
