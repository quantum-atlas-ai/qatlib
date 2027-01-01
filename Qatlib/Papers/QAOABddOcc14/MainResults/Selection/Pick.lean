/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A deterministic comparison rule for approximate optimization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open GridBound (width)
open Expansion
open scoped Nat

variable {N k : ℕ}

/-- Compare only rational numbers. Ties go to the first index. -/
def pick (A : E3Instance n) (D N k : ℕ) : Fin (N+1) :=
  ((List.finRange (N+1)).argmax (fun i => rate A D k (relative i))).getD 0

/-- The selected index really does dominate every score on the mesh. -/
theorem best (A : E3Instance n) (hd : 0 < D) (hk : Odd k) (i : Fin (N+1)) :
    model A k (sample D i) ≤ model A k (sample D (pick A D N k)) := by
  let f := fun j : Fin (N+1) => rate A D k (relative j)
  have hm : i ∈ List.finRange (N+1) := List.mem_finRange i
  have ha : pick A D N k ∈ (List.finRange (N+1)).argmax f := by
    change ((List.finRange (N+1)).argmax f).getD 0 ∈ _
    cases e : (List.finRange (N+1)).argmax f with
    | none =>
      rw [List.argmax_eq_none.mp e] at hm
      contradiction
    | some _ => simp
  have he := List.le_of_mem_argmax hm ha
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt D by positivity)
  unfold sample
  rw [← rate_eq _ hd hk,← rate_eq _ hd hk]
  exact_mod_cast he

/-- Every relative mesh setting has the original geometric truncation
error. The result covers the two endpoints. -/
theorem trial_error (hb : A.BoundedOccurrence D) (hd : 0 < D) (hk : Odd k)
    (hN : 0 < N) (i : Fin (N+1)) :
    |value A (sample D i) - model A k (sample D i)| ≤
      A.numEquations / (2:ℝ) * (9/10)^(k+2) := by
  refine (aggregate hb hd hk _).trans ?_
  have h : 9 * Real.sqrt D * |sample D i| ≤ 9/10 := by
    refine (mul_le_mul_of_nonneg_left (sample_le D hN i) (by positivity)).trans_eq ?_
    unfold width
    field_simp
  gcongr

/-- Uniform regret with independent mesh and Taylor budgets. -/
theorem regret (hb : A.BoundedOccurrence D) (hd : 0 < D) (hk : Odd k)
    (hN : 0 < N) {γ : ℝ} (hγ : |γ| ≤ width D) :
    value A γ - value A (sample D (pick A D N k)) ≤
      4 * (A.numEquations:ℝ)^2 / N + A.numEquations * (9/10:ℝ)^(k+2) := by
  obtain ⟨i,hi⟩ := cover A hd hN hγ
  have h₁ := (abs_le.mp (trial_error hb hd hk hN i)).2
  have h₂ := (abs_le.mp (trial_error hb hd hk hN (pick A D N k))).1
  linarith only [hi,h₁,h₂,best A hd hk i]

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
