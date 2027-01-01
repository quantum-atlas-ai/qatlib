/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.GroundEnergy
public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralBranch
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Using spectral data confined to the switching interval

The gap assumption in [ElgartHagedorn2012SwitchAdiab, Assumption I.1]
is imposed only for times in [0,1]. The switch is constant before zero
and after one, so no additional spectral certificates are required on
the tails. A separate constructor follows the bottom of the spectrum
without requiring any external choice of eigenvalue.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A smooth switch whose derivative is supported on [0,1] has constant closed
tails. Clamping the rescaled time to the switching interval leaves H unchanged. -/
theorem clamp_switch {H : ℝ → (E →L[ℂ] E)} (hH : ContDiff ℝ ∞ H)
    (hs : Function.support (deriv H) ⊆ Icc (0 : ℝ) 1) (s : ℝ) :
    H (projIcc 0 1 zero_le_one s) = H s := by
  let Z := {t | deriv H t = 0}
  have hz : IsClosed Z := isClosed_eq (contDiff_infty_iff_deriv.mp hH).2.continuous continuous_const
  have he (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : t ∈ Z := by
    change deriv H t = 0
    by_contra hn
    exact ht (hs hn)
  have pair (T : Set ℝ) (hT : Convex ℝ T) (hz : T ⊆ Z) (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) :
      H x = H y := by
    have ht := hT.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hH.differentiable (by simp)) x)
      (fun t h => show ‖deriv H t‖ ≤ 0 from by rw [show deriv H t = 0 from hz h, norm_zero])
      hy hx
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at ht
    exact ht
  by_cases hl : s ≤ 0
  · have ht : Iio (0 : ℝ) ⊆ Z := fun t h => he t fun hm => (not_lt.mpr hm.1) h
    have hc := closure_minimal ht hz
    rw [closure_Iio] at hc
    rw [projIcc_of_le_left zero_le_one hl]
    exact pair _ (convex_Iic _) hc 0 s le_rfl hl
  by_cases hr : 1 ≤ s
  · have ht : Ioi (1 : ℝ) ⊆ Z := fun t h => he t fun hm => (not_lt.mpr hm.2) h
    have hc := closure_minimal ht hz
    rw [closure_Ioi] at hc
    rw [projIcc_of_right_le zero_le_one hr]
    exact pair _ (convex_Ici _) hc 1 s le_rfl hr
  rw [projIcc_of_mem zero_le_one (show s ∈ Icc (0 : ℝ) 1 from
    ⟨le_of_not_ge hl, le_of_not_ge hr⟩)]

namespace Branch

/-- Assemble a spectral branch using only interval data. Its energy agrees
with the supplied continuous selection on [0,1] and is constant on each tail. -/
def fromInterval (H : ℝ → (E →L[ℂ] E)) (e : ℝ → ℝ) (g : ℝ)
    (hH : ContDiff ℝ ∞ H) (hs : Function.support (deriv H) ⊆ Icc (0 : ℝ) 1)
    (he : ContinuousOn e (Icc 0 1)) (hi : ∀ t ∈ Icc (0 : ℝ) 1, Isolated (H t) (e t) g) :
    Branch E where
  H := H
  energy := fun t => e (projIcc 0 1 zero_le_one t)
  gap := g
  smooth := hH
  continuous := (continuousOn_iff_continuous_domRestrict.mp he).comp
    (continuous_projIcc (h := zero_le_one))
  isolated := by
    intro t
    have ht := hi (projIcc 0 1 zero_le_one t) (projIcc 0 1 zero_le_one t).property
    rw [clamp_switch hH hs] at ht
    exact ht

/-- On the physical interval, the extension selects exactly the originally supplied energy. -/
theorem fromInterval_energy (H : ℝ → (E →L[ℂ] E)) (e : ℝ → ℝ) (g : ℝ)
    (hH : ContDiff ℝ ∞ H) (hs : Function.support (deriv H) ⊆ Icc (0 : ℝ) 1)
    (he : ContinuousOn e (Icc 0 1)) (hi : ∀ t ∈ Icc (0 : ℝ) 1, Isolated (H t) (e t) g)
    {s : ℝ} (ht : s ∈ Icc (0 : ℝ) 1) :
    (fromInterval H e g hH hs he hi).energy s = e s := by
  change e (projIcc 0 1 zero_le_one s) = e s
  rw [projIcc_of_mem zero_le_one ht]

/-- Construct the ground branch directly from the smooth switch and the interval
excitation gap. The spectral bottom, projection and their regularity follow without
input eigenvectors, energy trajectories, or assumptions on multiplicity. -/
def ground [Nontrivial E] (H : ℝ → (E →L[ℂ] E)) (g : ℝ)
    (hH : ContDiff ℝ ∞ H) (hs : Function.support (deriv H) ⊆ Icc (0 : ℝ) 1)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t)) (hg : 0 < g)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ spectrum ℝ (H t), x ≠ groundEnergy (H t) →
      groundEnergy (H t) + g ≤ x) : Branch E := by
  have hi (t : ℝ) : Isolated (H t) (groundEnergy (H t)) g := by
    let u := projIcc 0 1 zero_le_one t
    have ht := isolated_ground (hh u u.property) hg (hgap u u.property)
    dsimp only [u] at ht
    rw [clamp_switch hH hs] at ht
    exact ht
  refine ⟨H, fun t => groundEnergy (H t), g, hH, ?_, hi⟩
  apply continuousOn_univ.mp
  exact ground_continuousOn hH.continuous.continuousOn (fun t _ => hi t)
    (fun t _ _ hx => (ground_isLeast (hi t).hermitian).2 hx)

end Branch

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
