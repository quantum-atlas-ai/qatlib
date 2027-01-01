/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every exponentially severe cut forces two genuine local peaks
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

variable {r : ℝ}

/-- Exponential failure of the flux comparison excludes a terminal limiting
parameter and either cut-adjacent alternative. -/
theorem two_peaks (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hs : Tendsto S U (𝓝 s)) (hs' : s ≤ 1)
    (hp : ∀ᶠ n in U, Bottleneck q n (S n) (X n) (I n) (J n) (P n) (exp (n*r))) :
    s < 1 ∧ (∀ᶠ n in U, Peak n (X n) (I n)) ∧ ∀ᶠ n in U, Peak n (X n) (J n) := by
  have hm := hp.mono fun _ h => h.1
  have hj := hp.mono fun _ h => h.2.1
  have he := hp.mono fun _ h => h.2.2.1
  have hv := hp.mono fun _ h => h.2.2.2.2.2
  have hl : ¬(∀ᶠ n in U, J n = P n+1) := fun h => by
    obtain ⟨_,h₁,h₂⟩ := (hv.and (right_flux hU hm hj he hr (Or.inl h))).exists
    exact h₁.not_ge h₂
  have hw := (Ultrafilter.eventually_or.mp
    (hp.mono fun _ h => h.2.2.2.2.1)).resolve_left hl
  have ht : s < 1 := hs'.lt_of_ne fun e => by
    subst s
    obtain ⟨_,h₁,h₂⟩ := (hv.and (right_flux hU hm hj he hr (Or.inr ⟨hs,hw⟩))).exists
    exact h₁.not_ge h₂
  refine ⟨ht,?_,hw⟩
  refine (Ultrafilter.eventually_or.mp (hp.mono fun _ h => h.2.2.2.1)).resolve_left ?_
  intro h
  have hk := (he.and hj).mono fun _ h => h.1.2.trans_le h.2
  have hh := left_square hU hs ht hm hk hr
  obtain ⟨n,h₁,hn,hg,h₂,h₃⟩ := (hm.and (hj.and (hk.and (hv.and (h.and hh))))).exists
  rw [h₃.1] at h₂
  exact h₂.not_ge ((h₁.product_le hg.le hn).1.trans h₃.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
