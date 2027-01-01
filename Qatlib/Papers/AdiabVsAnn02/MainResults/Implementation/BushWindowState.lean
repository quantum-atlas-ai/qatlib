/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTrim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nodal and derivative moments across exact integer restriction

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

/-- Short-chain moments with the derivative in physical mesh units. -/
structure SmoothChain (V : ℕ → ℕ → ℝ) : Prop where
  /-- Nodal probabilities against arbitrary polynomial weights. -/
  mass : Moments (fun n => n+1) point (fun n i => V n i^2)
  /-- First differences divided by the step before squaring. -/
  edges : Moments id point (fun n i => slopeAt n (V n) i^2)

/-- The projection of an ordered physical state has both bounds. -/
theorem Low.smooth (h : Low q S F₁) (hs : Centered S) : SmoothChain (projected S F₁) :=
  ⟨h.nodal,h.derivative hs⟩

/-- Exact physical restriction, simultaneous on every column in a trial family. -/
def restrictSpin (V : ℕ → ℕ → ℝ) (n : ℕ) := inside n (V n)

/-- Combination with fixed coefficients followed by restriction. -/
theorem restrict_combo (X Y : ℕ → ℝ) (U V : ℕ → ℕ → ℝ) (n : ℕ) :
    restrictSpin (fun n => X n • U n+Y n • V n) n =
      X n • restrictSpin U n+Y n • restrictSpin V n := rfl

/-- Both endpoints of each physical bond belong to the aligned grid. -/
theorem edge_match (n i : ℕ) (g : ℕ → ℝ) :
    alignedEdge n i*slopeAt n (inside n g) i^2 =
      stiffness (long n) (anchor n+i)*(g (anchor n+i+1)-g (anchor n+i))^2 := by
  rw [alignedEdge,slopeAt,inside,inside,← Nat.add_assoc,div_pow,mul_assoc,
    mul_div_cancel₀ _ (sq_pos_of_pos (mesh_pos n)).ne']

/-- The restriction has the required moment bounds even when the auxiliary
kinetic coefficient becomes small far from the physical interval. -/
theorem SmoothSpin.short (h : SmoothSpin long V) : SmoothChain (restrictSpin V) := by
  constructor
  · exact h.mass.restrict (J := fun n => n+1) (fun _ => le_rfl)
      (aligned_fits.mono fun _ hn => by omega)
  have ht := h.edges.restrict (J := id) (fun n => Nat.le_succ n)
    (aligned_fits.mono fun _ hn => hn.le)
  have hp := kinetic_pos
  refine (ht.left (show (0:ℝ) ≤ 4/kineticRate by positivity)).le ?_
  filter_upwards [aligned_bounds] with n hn i hi
  change i < n at hi
  refine ⟨sq_nonneg _,?_⟩
  rw [← edge_match,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [(hn i hi.le).1]

/-- The mass of a restriction agrees with the mass on the longer spin
up to an arbitrarily high-order tail. -/
theorem SmoothSpin.mass_restrict (h : SmoothSpin long V) (p : ℕ) :
    Rate p (fun n => mass₁ (long n) (V n)-mass₁ n (restrictSpin V n)) := by
  have he : ∀ᶠ n in atTop, anchor n+(n+1) ≤ long n+1 :=
    aligned_fits.mono fun _ hn => by omega
  have ht := h.mass.trim (J := fun n => n+1) (fun _ => le_rfl)
    (fun _ => Nat.le_succ _) he (constant_growth 1) p
  simpa only [one_mul] using! ht

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
