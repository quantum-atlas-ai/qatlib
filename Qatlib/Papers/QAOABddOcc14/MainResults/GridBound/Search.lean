/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Nodes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A physical witness from the finite grid in (40)–(42)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

open Real (pi)
open Readout Expansion

variable {n k D : ℕ} {A : E3Instance n}

/-- The analytic error bound specializes to the geometric decay factor
on all k+1 candidate angles. -/
theorem geometric (hb : A.BoundedOccurrence D) (hD : 0 < D) (hk : Odd k) (i : ℕ) :
    |qaoaExp A (-(angle D k i)) (pi/4) - model A k (angle D k i)| ≤
      A.numEquations / (2:ℝ) * (9/10)^(k+2) := by
  refine (aggregate hb hD hk _).trans ?_
  have h : 9 * Real.sqrt D * |angle D k i| ≤ 9/10 := by
    refine (mul_le_mul_of_nonneg_left (angle_bound D k i) (by positivity)).trans_eq ?_
    unfold width
    field_simp
  gcongr

/-- An actual sampled grid location for the Taylor bound of (41). -/
theorem equation41 (A : E3Instance n) (hD : 0 < D) (hk : Odd k) :
    ∃ i ≤ k, A.numEquations / (20 * Real.sqrt D * k) ≤
      |model A k (angle D k i)| := by
  have hk' : 0 < k := by obtain ⟨m,rfl⟩ := hk; omega
  obtain ⟨i,hi,h⟩ := best_node A hk (show 0 ≤ width D by unfold width;positivity)
  refine ⟨i,hi,?_⟩
  rw [angle,show A.numEquations / (20 * Real.sqrt D * k) =
      A.numEquations / (2:ℝ) * width D / k by unfold width;field_simp;ring]
  rw [div_le_iff₀ (by positivity),mul_comm _ (k : ℝ)]
  exact h

/-- The explicit search already produces a physical score bound before
the logarithmic choice of k. -/
theorem grid (hb : A.BoundedOccurrence D) (hD : 0 < D) (hk : Odd k) :
    ∃ i ≤ k, A.numEquations / (20 * Real.sqrt D * k) -
      A.numEquations / (2:ℝ) * (9/10)^(k+2) ≤ qaoaExp A (angle D k i) (pi/4) := by
  obtain ⟨i,hi,ha⟩ := equation41 A hD hk
  have hk' : 0 < k := by obtain ⟨m,rfl⟩ := hk; omega
  obtain ⟨j,hj,he⟩ := choose_sign A hk' hi D
  refine ⟨j,hj,?_⟩
  rw [he]
  have hu := geometric hb hD hk i
  rw [abs_sub_comm] at hu
  linarith only [ha,(abs_sub_abs_le_abs_sub _ _).trans hu]

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
