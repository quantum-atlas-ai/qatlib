/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The converse trial obtained by restriction and the exact rotating root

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

/-- The ordered trial condition in the long comparison basis. -/
def Trial (P : Doublet n a) (q : Bool) (g : ℕ → ℝ) : Prop :=
  ∃ x y, Mode q x y ∧ g = x • P.vec false+y • P.vec true

/-- Unit mass before restriction. -/
theorem Trial.unit {P : Doublet n a} (h : Trial P q g) : mass₁ n g = 1 := by
  obtain ⟨x,y,hm,rfl⟩ := h
  exact (P.test hm).1

/-- The composite map to the physical chain. -/
def bring (S : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (n : ℕ) :=
  lift n (S n) (restrictSpin V n)

/-- Select an upper Rayleigh direction at the requested physical index. -/
theorem select_high (hs : Centered S) (q : Bool) :
    ∃ V, SmoothSpin long V ∧ (∀ᶠ n in atTop, Trial (comparison S n) q (V n)) ∧
      ∀ᶠ n in atTop, levelAt q S n*mass₁ n (restrictSpin V n) ≤
        form n (S n) reserveAt (bring S V n) := by
  let u := fun n => (comparison S n).vec false
  let v := fun n => (comparison S n).vec true
  have ht : ∀ᶠ n in atTop, ∃ z : ℝ × ℝ, Mode q z.1 z.2 ∧
      levelAt q S n*total n (z.1 • bring S u n+z.2 • bring S v n) ≤
        form n (S n) reserveAt (z.1 • bring S u n+z.2 • bring S v n) := by
    filter_upwards [hs.near.inside] with n hn
    obtain ⟨x,y,hx,he⟩ := physical_direction hn.2 n q reserveAt (bring S u n) (bring S v n)
    exact ⟨(x,y),hx,he⟩
  obtain ⟨z,hz⟩ := ActionRate.select ht
  let X := fun n => (z n).1
  let Y := fun n => (z n).2
  let G := fun n => X n • u n+Y n • v n
  have hm : ∀ᶠ n in atTop, Mode q (X n) (Y n) := hz.mono fun _ hh => hh.1
  have hu : SmoothSpin long u := scalar_eigen hs.regular false
  have hv : SmoothSpin long v := scalar_eigen hs.regular true
  refine ⟨G,hu.combo hv hm,hm.mono (fun n hn => ⟨X n,Y n,hn,rfl⟩),?_⟩
  filter_upwards [hz] with n hn
  have he : X n • bring S u n+Y n • bring S v n = bring S G n := by
    simp only [bring,restrictSpin,G,inside_combo,lift_linear]
  replace hn := hn.2
  change levelAt q S n*total n (X n • bring S u n+Y n • bring S v n) ≤
    form n (S n) reserveAt (X n • bring S u n+Y n • bring S v n) at hn
  rw [he] at hn
  simpa only [bring,total_lift] using hn

/-- A full auxiliary comparison direction bounds the actual ordered level
up to mesh accuracy, including the restriction's loss of mass. -/
theorem upper_direction (hs : Centered S) (q : Bool) :
    ∃ G, SmoothSpin long G ∧ (∀ᶠ n in atTop, Trial (comparison S n) q (G n)) ∧
      Under (levelAt q S) (fun n => packet S n (G n)) := by
  obtain ⟨V,h,hv,he⟩ := select_high hs q
  have hm : Rate 2 (fun n => mass₁ n (restrictSpin V n)-1) := by
    refine ((h.mass_restrict 2).left (-1)).congr ?_
    filter_upwards [hv] with n hn
    rw [hn.unit]
    ring
  have ht : Rate 0 (fun n => mass₁ n (restrictSpin V n)) := h.short.mass.sum
  refine ⟨V,h,hv,?_⟩
  exact (((under_right ((hs.energy q).normalized hm)).trans (under_of_le he)).trans
    (lift_compare hs ht)).trans (under_left (h.comparison hs.near))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
