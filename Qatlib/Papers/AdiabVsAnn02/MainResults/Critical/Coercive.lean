/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SymmetricShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Confinement by the two nonnegative single-well terms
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

/-- In a nonnegative sum with a vanishing limit, both summands vanish. -/
theorem split_vanish (hf : ∀ᶠ n in U, 0 ≤ F n) (hg : ∀ᶠ n in U, 0 ≤ G n)
    (h : Tendsto (fun n => (F n+G n)/5) U (𝓝 0)) :
    Tendsto F U (𝓝 0) ∧ Tendsto G U (𝓝 0) := by
  have he : Tendsto (fun n => F n+G n) U (𝓝 0) := by
    have hh := h.mul_const 5
    rw [zero_mul] at hh
    exact hh.congr' (Eventually.of_forall fun _ => div_mul_cancel₀ _ (by norm_num))
  exact ⟨squeeze_zero' hf (hg.mono fun _ hn => le_add_of_nonneg_right hn) he,
    squeeze_zero' hg (hf.mono fun _ hn => le_add_of_nonneg_left hn) he⟩

/-- A bounded upper energy with a bounded linear error forces bounded displacement
even when the stiffness degenerates along the sequence. -/
theorem symmetric_coercive (ha : Tendsto A U (𝓝 a)) (hb : Tendsto B U (𝓝 b))
    (ha' : 0 < a) (hb' : 0 < b) (hg : Limited U G)
    (he : ∀ᶠ n in U,
      (A n*(Z n*aspect F n)^2+B n*proportion F n^2)/5*Z n^2+G n*Z n ≤ r) : Limited U Z := by
  by_contra hz
  have h₁ : ∀ᶠ n in U, 0 ≤ A n*(Z n*aspect F n)^2 :=
    (ha.eventually (lt_mem_nhds ha')).mono fun _ hh => mul_nonneg hh.le (sq_nonneg _)
  have h₂ : ∀ᶠ n in U, 0 ≤ B n*proportion F n^2 :=
    (hb.eventually (lt_mem_nhds hb')).mono fun _ hh => mul_nonneg hh.le (sq_nonneg _)
  have h₀ : ∀ᶠ n in U, 0 ≤ (A n*(Z n*aspect F n)^2+B n*proportion F n^2)/5 :=
    (h₁.and h₂).mono fun _ e => div_nonneg (add_nonneg e.1 e.2) (by norm_num)
  have hh := split_vanish h₁ h₂ (quadratic_vanish hz hg h₀ he)
  exact scales_nonzero (vanish_large hz (small_square (vanish_cancel ha ha' hh.1)))
    (small_square (vanish_cancel hb hb' hh.2))

/-- Bounded potential response to every bounded displacement in the symmetric phase. -/
theorem symmetric_local (g : Setup U S X) (h : ∀ᶠ n in U, Single (S n) (Z n))
    (hv : Single s z) (hs : Tendsto S U (𝓝 s)) (hz : Tendsto Z U (𝓝 z)) :
    LocalPotential U S (unitScale (spring Z)) (origin Z) := by
  intro I hi hx
  obtain ⟨hd,hr⟩ := spring_bounds hz g.large
  have hu := hd.position (home_limit hz) hx
  obtain ⟨hp,hq⟩ := hv.continuous hs hz hu (home_open hv.pos)
  have ht := aspect_bound U (spring Z)
  have he : Limited U (restoring S Z I) :=
    (((limited hp).mul ((hx.mul ht).pow 2)).add ((limited hq).mul (hr.pow 2))).div
      tendsto_const_nhds (by norm_num : (0:ℝ) < 5)
  have hl := (g.secants hs hv.time.2 (origin Z) (fun n => pos n (I n))).mul ht
  apply ((he.mul (hx.pow 2)).add (hl.mul hx)).congr
  exact (h.and hi).mono fun _ e => (symmetric_shape e.1 e.2).symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
