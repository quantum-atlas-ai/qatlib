/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Arcs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Correctness of the finite output description

A maximizing point exists by compactness. If it is internal, the integer
critical polynomial vanishes at its cosine. The word returned by a valid
sign table then singles out one phase, even in the presence of ties.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open GridBound (width)
open Selection Real Set Polynomial

variable {n D : ℕ} {A : E3Instance n}

/-- The printed derivative degree budget. -/
def order (D : ℕ) := 3 * D + 1

/-- Validity of a finite code for the given instance. -/
def valid (D : ℕ) (A : E3Instance n) (z : Code (order D)) : Prop :=
  accepts (endpoint D) (toReal (slope D A)) (toReal (wave D A)) (toReal (square D A)) z

/-- A name decodes to the phase actually fed to the circuit. -/
def represents (D : ℕ) (A : E3Instance n) (z : Code (order D)) (γ : ℝ) : Prop :=
  ∃ x : ℝ, names (endpoint D) (toReal (slope D A)) z.1 x ∧ γ = -branch z.2 x

private theorem named_max (hb : A.BoundedOccurrence D) {γ : ℝ}
    (hg : γ ∈ Icc (-(width D)) (width D))
    (hm : IsMaxOn (value A) (Icc (-(width D)) (width D)) γ) :
    ∃ z : Name (order D), names (endpoint D) (toReal (slope D A)) z (cos γ) := by
  rcases hg.1.eq_or_lt with h|h
  · exact ⟨none, by simp [names,endpoint,← h]⟩
  rcases hg.2.eq_or_lt with e|e
  · exact ⟨none, by simp [names,endpoint,e]⟩
  have hz := (hm.isLocalMax (Icc_mem_nhds h e)).hasDerivAt_eq_zero (Selection.derivative A γ)
  exact ⟨some (thom _ _ _), by rw [names,slope_eval hb,hz,mul_zero]; exact ⟨rfl,rfl⟩⟩

private theorem max_square (hb : A.BoundedOccurrence D) (hd : 0 < D) {γ : ℝ}
    (hm : IsMaxOn (value A) (Icc (-(width D)) (width D)) γ) :
    ∀ x ∈ Icc (0 : ℝ) 1, endpoint D ≤ x →
      (toReal (square D A)).eval x ≤ (toReal (square D A)).eval (cos γ) := by
  intro x hx hlo
  let g := branch false x
  have hg : |g| ≤ width D := branch_bound hd false hlo
  have hr : value A g ≤ value A γ := hm (abs_le.mp hg)
  have hl : -value A g ≤ value A γ := by
    have hp : value A (-g) ≤ value A γ := hm (abs_le.mp (by rwa [abs_neg]))
    rw [value, neg_neg, GridBound.odd_phase] at hp
    exact hp
  have h : (value A g)^2 ≤ (value A γ)^2 := by
    exact sq_le_sq.mpr ((abs_le.mpr ⟨neg_le.mp hl,hr⟩).trans (le_abs_self _))
  rw [← branch_cos false hx, square_eval hb, square_eval hb, mul_pow (2 * (rows D : ℝ)),
    mul_pow (2 * (rows D : ℝ))]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The algebraic code family contains an exact optimizer of the original
quantum expectation, with no prior choice of a near-optimal grid. -/
theorem valid_exists (hb : A.BoundedOccurrence D) (hd : 0 < D) :
    ∃ z, valid D A z := by
  have hw := (width_bounds hd).1
  obtain ⟨γ,hg,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_le_self hw)) (Selection.continuous A).continuousOn
  obtain ⟨z,hz⟩ := named_max hb hg hm
  obtain ⟨hx,hlo⟩ := in_interval hd (abs_le.mpr hg)
  rcases le_total ((toReal (wave D A)).eval (cos γ)) 0 with h|h
  · exact ⟨(z,true),cos γ,hx,hlo,hz,h,max_square hb hd hm⟩
  exact ⟨(z,false),cos γ,hx,hlo,hz,h,max_square hb hd hm⟩

/-- Nonempty inputs have a nonzero integer critical polynomial. -/
theorem slope_ne (hb : A.BoundedOccurrence D) (hm : 0 < A.numEquations) :
    toReal (slope D A) ≠ 0 := by
  intro h
  have e := slope_initial hb
  rw [h, eval_zero] at e
  unfold rows at e
  exact (show (0 : ℝ) < (↑(2 ^ (6 * D + 3) : ℕ) : ℝ) * A.numEquations by positivity).ne e

/-- Exact decoding returns one feasible physical phase attaining the best
mean on the whole printed interval. -/
theorem valid_output (hb : A.BoundedOccurrence D) (hd : 0 < D) (hm : 0 < A.numEquations)
    {z : Code (order D)} (hz : valid D A z) :
    ∃ γ, represents D A z γ ∧ (∀ η, represents D A z η → η = γ) ∧
      |γ| ≤ width D ∧ ∀ φ : ℝ, |φ| ≤ width D → qaoaExp A φ (π/4) ≤ qaoaExp A γ (π/4) := by
  obtain ⟨x,hx,hlo,hname,ho,hmax⟩ := hz
  obtain ⟨hg,hg'⟩ := best_branch hb hd hx hlo ho hmax
  refine ⟨-branch z.2 x,⟨x,hname,rfl⟩,?_,by rwa [abs_neg],?_⟩
  · rintro η ⟨y,hy,rfl⟩
    have hp : (toReal (slope D A)).natDegree ≤ order D :=
      natDegree_map_le.trans (slope_degree hb)
    rw [unique_name (slope_ne hb hm) hp hy hname]
  intro φ hφ
  simpa only [neg_neg] using hg' (-φ) (by rwa [abs_neg])

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
