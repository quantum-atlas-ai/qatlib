/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicExterior
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic confinement on the central band at finite sizes

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)

/-- The central band has a lower potential bound by distance squared. -/
theorem inner_quadratic (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ band (margin (weight θ) (weight φ)),
      d*nearest (weight θ) (weight φ) x^2 ≤ V q t x-bottom q t := by
  obtain ⟨L,he⟩ := Prefactor.regularity hw hq (Prefactor.admissible hw)
  let c := margin (weight θ) (weight φ)
  have hc : 0 < c := (margin_bounds hw).1
  have ht := sub_pos.mpr hw.1.2
  have hl := he.pos
  refine ⟨2*(1-t)*c/L^2,by positivity,?_⟩
  intro x hx
  have hh := pow_le_pow_left₀ (nearest_nonneg _ _ _) (he.2.2.1 _ hx) 2
  apply le_trans _ (Prefactor.coercive q hw.1.2 hc hx)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(1-t)*c/L^2)).trans_eq
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hl 2).ne']

/-- Total loss from the discretized potential and the time displacement. -/
def floorCost (q : ℕ) (c M : ℝ) :=
  Prefactor.diagonalConstant q+2*Prefactor.edgeConstant c+M*bound q

/-- Right and left bonds and the binomial driver correction in one bound. -/
theorem inner_estimate (hn : 1000000 ≤ n) (hk : |κ| ≤ M)
    (h : Mode q n (whenAt n t κ) f) (hi : i ≤ n) (hc : 0 < c)
    (hx : position n i ∈ band c) :
    V q t (position n i)-floorCost q c M*step n ≤ floorAt q n (whenAt n t κ) i := by
  have hh := (Prefactor.diagonal h hn hi).1
  have h₁ := (abs_le.mp (Prefactor.next_error hn h.time hc hx)).2
  have h₂ := (abs_le.mp (Prefactor.prev_error hn h.time hc hx)).2
  have h₃ := (abs_le.mp (potential_change q (time_distance hk n t)
    (Set.Ioo_subset_Icc_self (Prefactor.interior hc hx)))).1
  have h₄ := dispersion q (whenAt n t κ) (position n i)
  unfold excess Prefactor.level at hh
  unfold floorAt height floorCost step
  linear_combination hh + h₁ + h₂ + h₃ - h₄

/-- A single coercive estimate on the entire finite lattice. -/
theorem confining (hw : Wells q t θ φ) (hq : 3 ≤ q) (hM : 0 < M) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      ∀ f, Mode q n (whenAt n t κ) f → ∀ i ≤ n,
        bottom q t+d*nearest (weight θ) (weight φ) (position n i)^2-C*step n ≤
          floorAt q n (whenAt n t κ) i := by
  obtain ⟨d₁,h₁,he⟩ := exterior_rows hw M
  obtain ⟨d₂,h₂,hi⟩ := inner_quadratic hw hq
  let c := margin (weight θ) (weight φ)
  have hc : 0 < c := (margin_bounds hw).1
  have hh : 0 < floorCost q c M := by
    unfold floorCost Prefactor.diagonalConstant Prefactor.edgeConstant bound
    positivity
  refine ⟨min d₁ d₂,floorCost q c M,lt_min h₁ h₂,hh,?_⟩
  filter_upwards [he,eventually_ge_atTop 1000000] with n h hn
  intro κ hk f hf i hin
  by_cases hx : position n i ∈ band c
  · have ht := inner_estimate hn hk hf hin hc hx
    have hz := (mul_le_mul_of_nonneg_right (min_le_right d₁ d₂)
      (sq_nonneg _)).trans (hi _ hx)
    linarith only [ht,hz]
  have h₀ : 0 < n := by omega
  have hx' := Tracking.position_bounds h₀ hin
  have hu : position n i ∈ exterior c := by
    refine ⟨hx',?_⟩
    change position n i ≤ c ∨ 1-c ≤ position n i
    by_contra! hg
    exact hx ⟨hg.1.le,hg.2.le⟩
  have hd := (mul_le_mul_of_nonneg_right (min_le_left d₁ d₂)
    (sq_nonneg _)).trans (mul_le_of_le_one_right h₁.le (nearest_le hw hx'))
  exact (sub_le_self _ (mul_nonneg hh.le (step_pos h₀).le)).trans
    ((add_le_add_right hd _).trans (h κ hk i hin hu))

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
