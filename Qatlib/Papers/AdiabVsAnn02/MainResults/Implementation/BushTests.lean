/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPhysicalPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sequences of admissible physical and comparison test states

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

/-- A physical direction with a Rayleigh upper bound and every required
moment of the density and the weighted differences. -/
structure Low (q : Bool) (S : ℕ → ℝ) (F₁ : ℕ → ℕ → ℝ × ℝ) : Prop where
  /-- Unit mass on the physical chain. -/
  unit : ∀ᶠ n in atTop, total n (F₁ n) = 1
  /-- Energy bounded by the selected exact level. -/
  cost : ∀ᶠ n in atTop, form n (S n) reserveAt (F₁ n) ≤ levelAt q S n
  /-- Probability moments. -/
  mass : Moments (fun n => n+1) point (fun n i => mass₂ (F₁ n i))
  /-- Weighted kinetic energy moments. -/
  edges : Moments id point (fun n i => conduct n (S n) i*mass₂ (F₁ n (i+1)-F₁ n i))

/-- Any chosen sequence of admissible combinations of the two physical
eigenstates has the required moments. -/
theorem Centered.low (h : Centered S) (P : ∀ n, PhysicalPair n (S n))
    (hm : ∀ᶠ n in atTop, Mode q (X n) (Y n)) :
    Low q S (fun n => X n • (P n).vec false+Y n • (P n).vec true) := by
  obtain ⟨h₀,g₀⟩ := h.control (q := false) (F₁ := fun n => (P n).vec false)
    (Eventually.of_forall fun n => (P n).state _)
  obtain ⟨h₁,g₁⟩ := h.control (q := true) (F₁ := fun n => (P n).vec true)
    (Eventually.of_forall fun n => (P n).state _)
  have hv : ∀ᶠ n in atTop, ∀ i, i < n → 0 ≤ conduct n (S n) i :=
    h.safe.mono fun _ hh i hi => (conduct_bounds hh.inside hi).1
  obtain ⟨hr,he⟩ := combo_moments h₀ h₁ g₀ g₁ hv hm
  have ht := (h.near.inside.and hm).mono fun n hn => (P n).combo hn.1.2 reserveAt hn.2
  exact ⟨ht.mono fun _ hh => hh.1,ht.mono fun _ hh => hh.2,hr,he⟩

/-- A scalar sequence on the comparison spins with uniformly summable
density and kinetic energy at every polynomial weight. -/
structure SmoothSpin (I : ℕ → ℕ) (G : ℕ → ℕ → ℝ) : Prop where
  /-- Uniform moments of the density. -/
  mass : Moments (fun n => I n+1) (fun n => site (I n)) (fun n i => G n i^2)
  /-- Uniform moments of the gradients. -/
  edges : Moments I (fun n => site (I n))
    (fun n i => stiffness (I n) i*(G n (i+1)-G n i)^2)

variable {D : ∀ n, Doublet (I n) (A n)}

/-- Eigenvectors at arbitrary regular lengths form such a sequence. -/
theorem scalar_eigen (h : ∀ᶠ n in atTop, Regular (D n)) (q : Bool) :
    SmoothSpin I (fun n => (D n).vec q) := by
  have hv := chain_moments (I := I) (U := fun n => site (I n)) (V := fun n => stiffness (I n))
    (F₁ := fun n => single ((D n).vec q)) (X := fun n => spacing (I n) width)
    (by norm_num : (0:ℝ) < 5) (h.mono fun _ hh => hh.chain q)
  exact ⟨by simpa only [single_norm] using hv.1,by simpa only [single_step] using hv.2⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
