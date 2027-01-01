/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSecants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transferring finite divided differences to the scalar variational minimum

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- Matching finite doublets for the unshifted limiting gap in a common band. -/
structure Sequence where
  /-- Number of bonds at each stage. -/
  count : ℕ → ℕ
  /-- A choice of both low states at each real quadratic coefficient. -/
  pair : ∀ n a, Doublet (count n) a
  /-- Eventual bounds are needed only at each fixed parameter. -/
  regular : ∀ a, Band a → ∀ᶠ n in atTop, Regular (pair n a)
  /-- The scalar limit of the two-level splitting. -/
  limit : ∀ a, Band a → Tendsto (fun n => delta (pair n a)) atTop (𝓝 (separation a))

/-- The second-order remainder divided by the square of a nonzero step. -/
def divided (a r b : ℝ) := (separation b-separation a-(b-a)*r)/(b-a)^2

/-- A shared first-order coefficient with uniform control of the remaining terms. -/
structure Fit (a r : ℝ) : Prop where
  /-- Bounded coefficients even at arbitrarily small steps. -/
  bound : ∀ b, Band b → b ≠ a → divided a r b ≤ 6
  /-- All quadratic coefficients referenced to a have small oscillation. -/
  compare : ∀ b c, Band b → Band c → b ≠ a → c ≠ a →
    divided a r b-0.0106 ≤ divided a r c

/-- A common ultrafilter limit of the bounded finite slopes controls
the second remainder at *every* nonzero step based at a. -/
theorem Sequence.fit (S : Sequence) (ha : Band a) : ∃ r, Fit a r := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hP := (S.regular a ha).filter_mono hU
  obtain ⟨r,_,hr⟩ := ActionRate.compact_limit (S := fun n => speed (S.pair n a))
    (hP.mono fun _ h => h.speed_bound)
  have hc (b : ℝ) (hb : Band b) (he : b ≠ a) :
      Tendsto (fun n => bend (S.pair n a) (S.pair n b)) U (𝓝 (divided a r b)) := by
    have hh := ((S.limit b hb).sub (S.limit a ha)).mono_left hU
    refine ((hh.sub (hr.const_mul (b-a))).div_const ((b-a)^2)).congr' ?_
    filter_upwards [hP,(S.regular b hb).filter_mono hU] with n hp hq
    rw [hp.gap_eq hq he,div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr he))]
    ring
  refine ⟨r,⟨?_,?_⟩⟩
  · intro b hb he
    refine le_of_tendsto (hc b hb he) ?_
    filter_upwards [hP,(S.regular b hb).filter_mono hU] with n hp hq
    exact (hp.bend hq he).2
  intro b c hb hc' he hf
  refine le_of_tendsto_of_tendsto ((hc b hb he).sub_const _) (hc c hc' hf) ?_
  filter_upwards [hP,(S.regular b hb).filter_mono hU,(S.regular c hc').filter_mono hU]
    with n hp hq hd
  exact hp.transfer hq hd he hf

/-- The quadratic upper comparison is valid on both sides of the base point. -/
theorem Fit.upper (h : Fit a r) (hb : Band b) (he : b ≠ a) :
    separation b ≤ separation a+(b-a)*r+6*(b-a)^2 := by
  have ht := (div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr he))).mp (h.bound b hb he)
  linarith only [ht]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
