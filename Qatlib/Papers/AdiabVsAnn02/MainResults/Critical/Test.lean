/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Kinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An interior variational test for bounded and strict upper estimates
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

/-- A bounded upper estimate for the true ground energy on the chosen scale. -/
def Upper (U : Ultrafilter ℕ) (S D A : ℕ → ℝ) (X : ℕ → Shape) :=
  ∃ r : ℝ, ∀ᶠ n in U, cost S D A X n ≤ r

/-- Bounded potential response on moving layers within a bounded number
of trial widths of an interior well. -/
def LocalPotential (U : Ultrafilter ℕ) (S D A : ℕ → ℝ) :=
  ∀ I : ℕ → ℕ, (∀ᶠ n in U, I n ≤ n) → Limited U (coord D A I) →
    Limited U (potential S D A I)

/-- The same selected layer works for every proposed strict limiting threshold. -/
theorem Scale.test (h : Scale U D) (g : Setup U S X) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ (I : ℕ → ℕ) (u : ℝ), u ∈ Set.Icc (-1:ℝ) 1 ∧
      (∀ᶠ n in U, I n ≤ n) ∧ Tendsto (coord D A I) U (𝓝 (-u)) ∧
      ∀ v r : ℝ, Tendsto (potential S D A I) U (𝓝 v) →
        v*bump u+5*((1-s)*span a)*evenPart u 0 < r*bump u →
          ∀ᶠ n in U, cost S D A X n < r := by
  obtain ⟨I,C,u,h₁,h₂,h₃,h₄,h₅⟩ := h.probe g ha hu
  have hp := h.position ha (limited h₃)
  refine ⟨I,u,h₁,h₄,h₃,?_⟩
  intro v r hv hr
  have he := hv.add (h.site_error hs ht g h₄ hp hu C)
  rw [add_zero] at he
  exact probe_lt h₂ he (h.kinetic_limit g h₄ hs hp hu h₂ C) h₅ hr

/-- A finite potential response always gives a valid threshold. In the
zero-weight case the even kinetic term is strictly negative. -/
theorem threshold (hb : 0 < b) (u v : ℝ) :
    ∃ r : ℝ, v*bump u+5*b*evenPart u 0 < r*bump u := by
  by_cases hu : 1-u^2 = 0
  · refine ⟨0,?_⟩
    rw [bump,hu,evenPart]
    linarith only [hb,congrArg (fun z => b*z) hu]
  have ht : 0 < bump u := sq_pos_of_ne_zero hu
  let w := v*bump u+5*b*evenPart u 0
  exact ⟨w/bump u+1,(div_lt_iff₀ ht).mp (lt_add_one _)⟩

/-- Every moving center with bounded potential response admits a bounded energy excess. -/
theorem Scale.upper (h : Scale U D) (g : Setup U S X) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1)
    (hp : LocalPotential U S D A) : Upper U S D A X := by
  obtain ⟨I,u,_,hi,hx,he⟩ := h.test g hs ht ha hu
  obtain ⟨v,hv⟩ := (hp I hi (limited hx)).limit
  obtain ⟨r,hr⟩ := threshold (mul_pos (sub_pos.mpr ht) (span_pos hu)) u v
  exact ⟨r,(he _ _ hv hr).mono fun _ hh => hh.le⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
