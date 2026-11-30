/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.NullLinking.MagneticFiberPair

/-!
# Transport of the complement of two linked magnetic fibers

[IrvineBouwmeester2008KnottedLight], Fig. 2, describes preservation of the
linked magnetic fibers under evolution. The same reflected ray
homeomorphism transports both literal fibers simultaneously, including
their complement. For distinct finite nonzero labels the transported
oriented circles have Gauss linking number one.

See [the published article](https://doi.org/10.1038/nphys1056).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.KnottedLight08.NullLinking

open Set
open Qatlib.Papers.KnottedLight08.NullLinking
open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.SuperfluidHel18.CenterlineCL

/-- Reflected-ray transport is continuous jointly in time and position. -/
theorem continuous_reflected_ray_transport :
    Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => batemanRay (-p.1) p.2) :=
  continuous_batemanRay_joint.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)

/-- The same ambient homeomorphism carries both literal magnetic fibers
to the required time slice and gives a homeomorphism of their complements. -/
def magneticLinkComplementHomeomorph (t : ℝ) (w z : ℂ) :
    ((magneticFiberAt 0 w ∪ magneticFiberAt 0 z)ᶜ : Set (ℝ × ℝ × ℝ)) ≃ₜ
    ((magneticFiberAt t w ∪ magneticFiberAt t z)ᶜ : Set (ℝ × ℝ × ℝ)) := by
  let ray := batemanSliceHomeomorph (-t)
  have himage : ray '' (magneticFiberAt 0 w ∪ magneticFiberAt 0 z)ᶜ =
      (magneticFiberAt t w ∪ magneticFiberAt t z)ᶜ := by
    rw [ray.image_compl, Set.image_union]
    change (batemanRay (-t) '' magneticFiberAt 0 w ∪
      batemanRay (-t) '' magneticFiberAt 0 z)ᶜ = _
    rw [magnetic_fiber_at_eq_reflected_ray_image, magnetic_fiber_at_eq_reflected_ray_image]
  exact (ray.image _).trans (Homeomorph.setCongr himage)

/-- Distinct finite affine labels give disjoint physical fibers at every time. -/
theorem distinct_magnetic_fibers_disjoint (t : ℝ) {w z : ℂ} (h : w ≠ z) :
    Disjoint (magneticFiberAt t w) (magneticFiberAt t z) := by
  apply Set.disjoint_left.mpr
  intro s hs ht
  exact h (hs.2.symm.trans ht.2)

/-- The literal fiber pair keeps its link complement and its oriented
linking number at every time for distinct finite nonzero labels. -/
theorem magnetic_link_complement_and_gauss_number (u v p q t : ℝ)
    (huv : 0 < u ^ 2 + v ^ 2) (hpq : 0 < p ^ 2 + q ^ 2)
    (hne : ((u : ℂ) + Complex.I * (v : ℂ)) ≠ ((p : ℂ) + Complex.I * (q : ℂ))) :
    Nonempty (((range (magneticCircleAt u v 0) ∪ range (magneticCircleAt p q 0))ᶜ :
      Set (ℝ × ℝ × ℝ)) ≃ₜ
      ((range (magneticCircleAt u v t) ∪ range (magneticCircleAt p q t))ᶜ :
        Set (ℝ × ℝ × ℝ))) ∧
    gaussLinking (cartesianCoordinates ∘ magneticCircleAt u v t)
      (cartesianCoordinates ∘ magneticCircleAt p q t) = 1 := by
  refine ⟨?_, gaussLinking_magnetic_circles_eq_one u v p q t huv hpq hne⟩
  rw [range_magnetic_circle_at u v 0 huv, range_magnetic_circle_at p q 0 hpq,
    range_magnetic_circle_at u v t huv, range_magnetic_circle_at p q t hpq]
  exact ⟨magneticLinkComplementHomeomorph t _ _⟩

end Qatlib.Papers.KnottedLight08.NullLinking
