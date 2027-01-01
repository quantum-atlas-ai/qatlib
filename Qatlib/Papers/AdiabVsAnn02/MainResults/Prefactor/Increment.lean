/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform single-step estimates for the corrected exponent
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

variable {L d σ H : ℝ}

/-- Every increment is bounded and is approximated at either end
by the corresponding corrected slope with an O(1/n) error. -/
theorem increment_bound (ht : t < 1) (hc : 0 < c) (hr : Regularity q t a b c L)
    (h : Scale H n d) (hσ : |σ| = 1)
    (hu : position n i ∈ band c) (hv : position n (i+1) ∈ band c) :
    let f := travel q t a b d σ n
    let y := f (i+1)-f i
    |y| ≤ L+2 ∧
      |y-incline q t a b d σ (position n i)| ≤ (L+2)/n ∧
      |y-incline q t a b d σ (position n (i+1))| ≤ (L+2)/n := by
  intro f y
  obtain ⟨z,hz,he,h₁,h₂⟩ := sample q ht a b h σ hc hu hv
  change y = _ at he
  rw [he]
  have hp : 0 ≤ L+2 := by linarith only [hr.1]
  refine ⟨incline_bound ht hc hr h hσ hz,?_,?_⟩
  · apply (incline_lip hr h.2.2.1 hσ hz hu).trans
    exact (mul_le_mul_of_nonneg_left h₁ hp).trans_eq (by ring)
  apply (incline_lip hr h.2.2.1 hσ hz hv).trans
  exact (mul_le_mul_of_nonneg_left h₂ hp).trans_eq (by ring)

/-- The increasing correction has a uniform lower bound on every step
between the indicated weights. -/
theorem step_on_band (q : ℕ) (ht : t < 1) (hc : Admissible a b c)
    (h : Scale H n d) (hu : position n i ∈ band c) (hv : position n j ∈ band c)
    (hik : i ≤ k) (hkj : k < j) :
    let f := travel q t a b d 1 n
    1/(2*(n:ℝ)) ≤ f (k+1)-f k := by
  apply step_lower q ht hc h
  · exact ⟨hu.1.trans (position_mono n hik),(position_mono n hkj.le).trans hv.2⟩
  exact ⟨hu.1.trans (position_mono n (by omega)),(position_mono n hkj).trans hv.2⟩

/-- The increasing correction preserves the order of all grid points in the band. -/
theorem travel_mono (q : ℕ) (ht : t < 1) (hc : Admissible a b c)
    (h : Scale H n d) (hu : position n i ∈ band c) (hv : position n j ∈ band c)
    (hij : i ≤ j) :
    travel q t a b d 1 n i ≤ travel q t a b d 1 n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hw : position n j ∈ band c :=
      ⟨hu.1.trans (position_mono n hj),(position_mono n (Nat.le_succ j)).trans hv.2⟩
    exact (ih hw).trans (sub_nonneg.mp
      (le_trans (by positivity : 0 ≤ 1/(2*(n:ℝ))) (step_lower q ht hc h hw hv)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
