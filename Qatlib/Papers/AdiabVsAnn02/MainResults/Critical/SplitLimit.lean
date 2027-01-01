/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Before
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closure of the two-well parameter family at the endpoint
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Closed limiting family, allowing the degenerate endpoint separately. -/
def ClosedTwin (s x y : ℝ) := Twin s x y ∨ (s = 1 ∧ x = 0 ∧ y = 1)

/-- Useful inequalities retained at the endpoint. -/
theorem ClosedTwin.bounds (h : ClosedTwin s x y) :
    0 < s ∧ 0 ≤ x ∧ 0 < y ∧ y ≤ 1 := by
  rcases h with h|⟨rfl,rfl,rfl⟩
  · exact ⟨by linarith only [h.time_lower],h.pos.le,h.pos.trans_le h.order,h.top⟩
  exact ⟨zero_lt_one,le_rfl,zero_lt_one,le_rfl⟩

/-- Every moving asymmetric configuration has a limit of one of the
two explicit types. No rate of approach to the endpoint is assumed. -/
theorem split_limit (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) :
    ∃ s x y, ClosedTwin s x y ∧ Tendsto S U (𝓝 s) ∧
      Tendsto X₀ U (𝓝 x) ∧ Tendsto Y₀ U (𝓝 y) := by
  obtain ⟨s,hs,hs'⟩ := compact_limit (S := S) (a := critical) (b := 1)
    (h.mono fun _ e => ⟨e.start,e.stop.le⟩)
  obtain ⟨x,hx,hx'⟩ := compact_limit (S := X₀) (a := 0) (b := 1)
    (h.mono fun _ e => ⟨e.pos.le,e.order.trans e.top⟩)
  obtain ⟨y,hy,hy'⟩ := compact_limit (S := Y₀) (a := 0) (b := 1)
    (h.mono fun _ e => ⟨e.pos.le.trans e.order,e.top⟩)
  have ho := le_of_tendsto_of_tendsto hx' hy' (h.mono fun _ e => e.order)
  have hb := ge_of_tendsto (hx'.add hy') (h.mono fun _ e => e.bounds.2.1)
  have he : (x+y)^2+(x*y)^2 = 1 := tendsto_nhds_unique
    (((hx'.add hy').pow 2).add ((hx'.mul hy').pow 2))
    (tendsto_const_nhds.congr' (h.mono fun _ e => e.circle.symm))
  have hr : (1-s)*(x+y) = s*(x*y) := tendsto_nhds_unique
    ((tendsto_const_nhds.sub hs').mul (hx'.add hy'))
    ((hs'.mul (hx'.mul hy')).congr' (h.mono fun _ e => e.equation.symm))
  refine ⟨s,x,y,?_,hs',hx',hy'⟩
  have hp : 0 < y := by linarith only [ho,hb]
  rcases hs.2.eq_or_lt with hs₁|hs₁
  · subst s
    have hx₁ : x = 0 := (mul_eq_zero.mp (by linarith only [hr] : x*y = 0)).resolve_right hp.ne'
    subst x
    have hy₁ : y = 1 := (sq_eq_sq₀ hp.le zero_le_one).mp (by linarith only [he])
    exact Or.inr ⟨rfl,rfl,hy₁⟩
  left
  refine ⟨hs.1,hs₁,?_,ho,hy.2,he,hr⟩
  apply hx.1.lt_of_ne
  intro hh
  have hh' := mul_pos (sub_pos.mpr hs₁) (show 0 < x+y by linarith only [hb])
  rw [hr,← hh,zero_mul,mul_zero] at hh'
  exact lt_irrefl _ hh'

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
