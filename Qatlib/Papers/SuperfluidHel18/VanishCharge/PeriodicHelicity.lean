/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SuperfluidHel18.VanishCharge.ClebschFieldBridge
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Boundary cancellation for smooth Clebsch helicity

The classical helicity density discussed by [Kedia2018SuperfluidHelicity],
Sec. III, is the divergence of the Clebsch flux for globally defined smooth
potentials. On a box, the oriented face integrals vanish either when the
normal flux vanishes on each face or when globally single-valued potentials
are periodic under the three translations that identify opposite faces.
The periodic case derives matching derivative traces from the potentials.

See [the published article](https://doi.org/10.1103/PhysRevFluids.3.104702).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfluidHel18.VanishCharge

open BoxIntegral MeasureTheory Set
open Qatlib.Papers.KnottedLight08.HopfField
open Qatlib.Papers.SuperfluidHel18.VanishCharge

/-- The vector identifying the lower and upper face normal to coordinate `i`. -/
def faceTranslation (I : Box (Fin 3)) (i : Fin 3) : Fin 3 → ℝ :=
  Pi.single i (I.upper i - I.lower i)

/-- A single-valued potential that descends under all three box translations. -/
def FacePeriodic (I : Box (Fin 3)) (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ i, Function.Periodic f (faceTranslation I i)

/-- The same coordinate on opposite faces differs by the normal translation. -/
theorem lower_face_add_translation (I : Box (Fin 3)) (i : Fin 3) (y : Fin 2 → ℝ) :
    i.insertNth (I.lower i) y + faceTranslation I i = i.insertNth (I.upper i) y := by
  apply funext
  intro j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [faceTranslation]
  · simp [faceTranslation, Fin.succAbove_ne]

/-- The gradient of a periodic potential has the same period. -/
theorem gradJet_periodic {f : (Fin 3 → ℝ) → ℝ} {v : Fin 3 → ℝ}
    (hf : Function.Periodic f v) : Function.Periodic (gradJet f) v := by
  intro x
  have he : (fun y => f (y + v)) = f := funext hf
  have hd : fderiv ℝ f (x + v) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right (𝕜 := ℝ) v, he]
  funext i
  show dPart i f (x + v) = dPart i f x
  simp only [dPart, hd]

/-- The flux has matching traces on paired faces when all three potentials
descend to the periodic domain. -/
theorem clebschFlux_opposite_faces {φ α β : (Fin 3 → ℝ) → ℝ} {I : Box (Fin 3)}
    (hφ : FacePeriodic I φ) (hα : FacePeriodic I α) (hβ : FacePeriodic I β)
    (i : Fin 3) (y : Fin 2 → ℝ) :
    clebschFlux φ α β (i.insertNth (I.upper i) y) i =
      clebschFlux φ α β (i.insertNth (I.lower i) y) i := by
  rw [← lower_face_add_translation I i y]
  simp only [clebschFlux, hφ i _, gradJet_periodic (hα i) _, gradJet_periodic (hβ i) _]

/-- Under global single-valuedness and periodic identification of the
potentials, opposite fluxes cancel in the three-dimensional helicity integral. -/
theorem integral_clebschHelicityDensity_eq_zero_of_periodic
    (φ α β : (Fin 3 → ℝ) → ℝ) (I : Box (Fin 3))
    (hφ : ContDiff ℝ 1 φ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (hp : FacePeriodic I φ) (ha : FacePeriodic I α) (hb : FacePeriodic I β) :
    (∫ x in (I : Set (Fin 3 → ℝ)), clebschHelicityDensity φ α β x) = 0 := by
  rw [integral_clebschHelicityDensity_eq_faceFlux φ α β I hφ hα hβ]
  simp only [clebschFlux_opposite_faces hp ha hb, sub_self, Finset.sum_const_zero]

/-- A zero normal component of vorticity on each face also makes the
integrated helicity vanish for globally defined smooth Clebsch potentials. -/
theorem integral_clebschHelicityDensity_eq_zero_of_tangent_vorticity
    (φ α β : (Fin 3 → ℝ) → ℝ) (I : Box (Fin 3))
    (hφ : ContDiff ℝ 1 φ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (ht : ∀ i (y : Fin 2 → ℝ) (s : ℝ), s = I.lower i ∨ s = I.upper i →
      cross3 (gradJet α (i.insertNth s y)) (gradJet β (i.insertNth s y)) i = 0) :
    (∫ x in (I : Set (Fin 3 → ℝ)), clebschHelicityDensity φ α β x) = 0 := by
  rw [integral_clebschHelicityDensity_eq_faceFlux φ α β I hφ hα hβ]
  simp only [clebschFlux, ht _ _ _ (Or.inl rfl), ht _ _ _ (Or.inr rfl), mul_zero,
    MeasureTheory.integral_zero, sub_self, Finset.sum_const_zero]

end Qatlib.Papers.SuperfluidHel18.VanishCharge
