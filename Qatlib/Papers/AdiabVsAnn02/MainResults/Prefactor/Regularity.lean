/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Lipschitz
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Separation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided linear control of the phase near either well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L : ℝ}

/-- An upper bound on a compact interval for the ratio of sinh to its argument. -/
theorem sine_ratio (hu : 0 ≤ u) (hv : u ≤ v) : sinh u ≤ cosh v*u := by
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope sinh cosh h continuous_sinh.continuousOn
    (fun y _ => hasDerivAt_sinh y)
  rw [sinh_zero,sub_zero,sub_zero,eq_div_iff h.ne'] at he
  exact he.symm.trans_le (mul_le_mul_of_nonneg_right
    (cosh_strictMonoOn.monotoneOn hz.1.le (hu.trans hv) (hz.2.le.trans hv)) hu)

/-- The phase is bounded and Lipschitz, and grows at least linearly
in distance from the nearer of its two zeros. -/
def Regularity (q : ℕ) (t a b c L : ℝ) :=
  1 ≤ L ∧ (∀ u ∈ band c, momentum q t u ≤ L) ∧
    (∀ u ∈ band c, nearest a b u ≤ L*momentum q t u) ∧
    ∀ u ∈ band c, ∀ v ∈ band c, |momentum q t u-momentum q t v| ≤ L*|u-v|

/-- All constants can be fixed using only the scalar problem. -/
theorem regularity (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hc : Admissible (weight θ) (weight φ) c) :
    ∃ L, Regularity q t (weight θ) (weight φ) c L := by
  obtain ⟨A,ha,hu,hf⟩ := phase_lipschitz hw hq hc
  obtain ⟨D,hd,hg⟩ := sine_lower hw hq hc.1
  refine ⟨max A (cosh A/D),ha.trans (le_max_left _ _),
    fun _ h => (hu _ h).trans (le_max_left _ _),?_,?_⟩
  · intro u h
    have hh := momentum_nonneg q hw.1.2 (interior hc.1 h)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
    exact (hg _ h).trans (sine_ratio hh (hu _ h))
  intro u h v h'
  exact (hf u h v h').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- Positivity of the common bound. -/
theorem Regularity.pos (h : Regularity q t a b c L) : 0 < L := zero_lt_one.trans_le h.1

/-- The phase increases at most linearly away from each zero. -/
theorem Regularity.from_zero (h : Regularity q t a b c L) (hu : u ∈ band c)
    (hv : v ∈ band c) (hb : Best q t v) :
    momentum q t u ≤ L*|u-v| := by
  have ht := (abs_le.mp (h.2.2.2 _ hu _ hv)).2
  rwa [ActionValues.phase_zero hb,sub_zero] at ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
