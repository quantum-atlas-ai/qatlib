/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushFormRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing a physical low direction orthogonal to the auxiliary ground column

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Selected doublet on the long spin at the actual scaled time parameter. -/
def comparison (S : ℕ → ℝ) (n : ℕ) :=
  states (long n) (long_pos n) (parameter S n)

/-- Both long-spin eigenstates have the uniform separation and moment bounds. -/
theorem Centered.regular (hs : Centered S) :
    ∀ᶠ n in atTop, Regular (comparison S n) := by
  filter_upwards [long_top.eventually regular_all,hs.band] with n hn ha
  exact hn _ ha _

/-- Embedded projection of the chosen physical column. -/
def mapped (S : ℕ → ℝ) (F : ℕ → ℕ → ℝ × ℝ) := pushSpin (projected S F)

/-- The exact normalization loss persists under zero extension. -/
theorem Low.mapped_mass (h : Low q S F₁) (hs : Centered S) :
    Rate 2 (fun n => mass₁ (long n) (mapped S F₁ n)-1) := by
  refine (((h.defect hs).lower (by decide : 2 ≤ 4)).left (-1)).congr ?_
  filter_upwards [aligned_fits] with n hn
  rw [mapped,pushSpin,extend_mass hn]
  ring

/-- The orthogonality test is imposed on the whole embedded vector. -/
theorem select_low (hs : Centered S) (q : Bool) :
    ∃ F, Low q S F ∧ ∀ᶠ n in atTop, q = true →
      dot (long n) ((comparison S n).vec false) (mapped S F n) = 0 := by
  let P := fun n => physical n (S n)
  let f := fun n => (P n).vec false
  let g := fun n => (P n).vec true
  have hh (n : ℕ) := (comparison S n).select q (mapped S f n) (mapped S g n)
  choose x y hm ho using hh
  refine ⟨fun n => x n • f n+y n • g n,hs.low P (Eventually.of_forall hm),?_⟩
  filter_upwards with n he
  simpa only [mapped,pushSpin,projected,lower_combo,extend_combo] using ho n he

/-- For each physical level there is a long vector with a nonnegative
Rayleigh excess and a full corrected cost below that physical level
up to mesh error. -/
theorem lower_direction (hs : Centered S) (q : Bool) :
    ∃ G, SmoothSpin long G ∧ Rate 2 (fun n => mass₁ (long n) (G n)-1) ∧
      (∀ᶠ n in atTop, q = true → dot (long n) ((comparison S n).vec false) (G n) = 0) ∧
      Under (fun n => packet S n (G n)) (levelAt q S) := by
  obtain ⟨F,h,hf⟩ := select_low hs q
  exact ⟨mapped S F,(h.smooth hs).extend,h.mapped_mass hs,hf,h.packet hs⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
