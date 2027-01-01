/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Grid
public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Readout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# How fine a grid suffices to approximate the true optimum

Control the loss of exhaustive grid search by an explicit function
of n, m, p and the number of subdivisions of each interval.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

namespace Optimization

variable (C : Clauses V I) {N : ℕ}

/-- The additive tolerance multiplied by the resolution. -/
def scale (m n p : ℕ) : ℝ := 2 * m * p * (n * Real.pi + m * (2*Real.pi))

/-- Every objective value has a nearby grid value, with a uniform
estimate independent of the predicate descriptions. -/
theorem approximate (hN : 0 < N) {a : Angles p} (ha : a ∈ box p) :
    ∃ g : Grid p N, |objective C a - objective C (angles g)| ≤
      scale (Fintype.card I) (Fintype.card V) p / N := by
  have hb (i : Fin p) := point_close hN Real.pi_pos (x := a.1 i)
    ⟨ha.1.1 i,ha.2.1 i⟩
  have hg (i : Fin p) := point_close hN (by positivity : 0 < 2 * Real.pi) (x := a.2 i)
    ⟨ha.1.2 i,ha.2.2 i⟩
  choose u hu using hb
  choose v hv using hg
  refine ⟨(u,v),(Sensitivity.mean_error C _ _ _ _).trans ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    add_le_add (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg (Fintype.card V)))
      (mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg (Fintype.card I)))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,scale]
  ring

/-- A known number of subdivisions suffices to put at least one trial
within ε of the true optimum. No classical oracle for Eq. (7) is used. -/
theorem near_maximum (p : ℕ) {ε : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hr : scale (Fintype.card I) (Fintype.card V) p / ε ≤ N) :
    ∃ g : Grid p N, maximum C p - ε ≤ objective C (angles g) := by
  obtain ⟨a,ha,he⟩ := (maximum_attained C p).1
  obtain ⟨g,hg⟩ := approximate C hN ha
  have hn : 0 < (N:ℝ) := by positivity
  have ht := (div_le_iff₀ hn).mpr
    (((div_le_iff₀ hε).mp hr).trans_eq (mul_comm _ _))
  rw [he] at hg
  exact ⟨g,by linarith only [(le_abs_self _).trans (hg.trans ht)]⟩

end Optimization

end Qatlib.Papers.QAOAOrig14.MainResults
