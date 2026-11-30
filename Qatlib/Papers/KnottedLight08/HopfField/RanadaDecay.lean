/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.HopfField.RanadaEnergy
public import Qatlib.Papers.KnottedLight08.HopfField.RanadaHelicity
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Decay and finite energy of the Rañada field

[IrvineBouwmeester2008KnottedLight], Eqs. (1)–(2), specify the two conjugated complex
field constructions and the printed Rañada scalars. An explicit exterior
radius keeps both affine denominators nonzero and bounds the two scalars
by an inverse radius. The global magnetic potential on the initial slice
has a quadratic radial energy denominator, and its transported
evaluation on ray tangent vectors retains the initial decay. The
electromagnetic energy is bounded by an integrable radial envelope at
each real time. Its coefficient retains the modulus squared of the
printed normalization `1/(4πi)`.

See [the published article](https://doi.org/10.1038/nphys1056).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.KnottedLight08.HopfField

open Bornology Filter MeasureTheory
open Qatlib.Papers.KnottedLight08.HopfField
open Qatlib.Papers.KnotLight13.TorusFamily
open scoped BigOperators Topology

/-- The norm of a real pair embedded as a complex number is at most the
sum of its absolute coordinates. -/
private theorem norm_of_real_pair_le (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ |a| + |b| := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul] using
    norm_add_le (a : ℂ) (Complex.I * (b : ℂ))

/-- The imaginary coordinate is bounded by the norm of the embedded pair. -/
private theorem abs_second_le_norm_pair (a b : ℝ) :
    |b| ≤ ‖(a : ℂ) + Complex.I * (b : ℂ)‖ := by
  simpa [Complex.add_im, Complex.mul_im] using
    Complex.abs_im_le_norm ((a : ℂ) + Complex.I * (b : ℂ))

/-- On the exterior chart both affine Rañada scalars decay as the inverse
radius. The explicit threshold covers the time dependence and excludes both
finite affine poles. -/
theorem ranada_scalars_norm_le (x y z t r : ℝ)
    (hr : 4 * (1 + |t|) ≤ r) (hrs : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    ‖ranadaEta x y z t‖ ≤ 256 / r ∧ ‖ranadaZeta x y z t‖ ≤ 256 / r := by
  let a := ranadaA x y z t
  have ht : |t| ≤ r / 4 := by linarith
  have hr4 : 4 ≤ r := by linarith [abs_nonneg t]
  have hrp : 0 < r := by linarith
  have hr2 : 16 ≤ r ^ 2 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact (sq_le_sq₀ (by norm_num) hrp.le).mpr hr4
  have hx : |x| ≤ r := (sq_le_sq₀ (abs_nonneg x) hrp.le).mp (by
    rw [sq_abs]; nlinarith [sq_nonneg y, sq_nonneg z])
  have hy : |y| ≤ r := (sq_le_sq₀ (abs_nonneg y) hrp.le).mp (by
    rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg z])
  have hz : |z| ≤ r := (sq_le_sq₀ (abs_nonneg z) hrp.le).mp (by
    rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg y])
  have ht2 : t ^ 2 ≤ (r / 4) ^ 2 := by
    rw [← sq_abs t]
    exact (sq_le_sq₀ (abs_nonneg t) (by positivity)).mpr ht
  have halo : r ^ 2 / 4 ≤ a := by dsimp [a, ranadaA]; nlinarith
  have hahi : a ≤ r ^ 2 := by dsimp [a, ranadaA]; nlinarith [sq_nonneg t]
  have hblo : r ^ 2 / 8 ≤ a - 1 := by dsimp [a, ranadaA]; nlinarith
  have hap : 0 ≤ a := (by positivity : 0 ≤ r ^ 2 / 4).trans halo
  have hbp : 0 ≤ a - 1 := (by positivity : 0 ≤ r ^ 2 / 8).trans hblo
  have hxy (u : ℝ) (hu : |u| ≤ r) : |t * u| ≤ r ^ 2 / 4 := by
    rw [abs_mul]
    calc
      _ ≤ r / 4 * r := mul_le_mul ht hu (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hA (u : ℝ) (hu : |u| ≤ r) : |a * u| ≤ r ^ 3 := by
    rw [abs_mul, abs_of_nonneg hap]
    calc
      _ ≤ r ^ 2 * r := mul_le_mul hahi hu (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hsmall : r ^ 2 / 4 ≤ r ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ r - 1 from by linarith)]
  have hP : |ranadaP x y z t| ≤ 2 * r ^ 3 := by
    change |a * x + t * y| ≤ _
    linarith only [abs_add_le (a * x) (t * y), hA x hx, hxy y hy, hsmall]
  have hQ : |ranadaQ x y z t| ≤ 2 * r ^ 3 := by
    have hb : |t * (a - 1)| ≤ r ^ 3 := by
      rw [abs_mul, abs_of_nonneg hbp]
      have ht' : |t| ≤ r := by linarith
      have hba : a - 1 ≤ r ^ 2 := by linarith
      calc
        _ ≤ r * r ^ 2 := mul_le_mul ht' hba hbp hrp.le
        _ = _ := by ring
    change |a * z + t * (a - 1)| ≤ _
    linarith only [abs_add_le (a * z) (t * (a - 1)), hA z hz, hb]
  have hR : |ranadaR x y z t| ≤ 2 * r ^ 3 := by
    change |t * x - a * y| ≤ _
    have h := abs_add_le (t * x) (-(a * y))
    rw [abs_neg, ← sub_eq_add_neg] at h
    linarith only [h, hxy x hx, hA y hy, hsmall]
  have hS : r ^ 4 / 64 ≤ ranadaS x y z t := by
    have ha : (r ^ 2 / 4) * (r ^ 2 / 8) ≤ a * (a - 1) :=
      mul_le_mul halo hblo (by positivity) hap
    have hlarge : r ^ 2 / 4 ≤ r ^ 4 / 64 := by
      nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr2)]
    have htz := (le_abs_self (t * z)).trans (hxy z hz)
    change _ ≤ a * (a - 1) - t * z
    nlinarith only [ha, hlarge, htz]
  have hquot (p q d : ℝ) (hp : |p| ≤ 2 * r ^ 3) (hq : |q| ≤ 2 * r ^ 3) :
      ‖((p : ℂ) + Complex.I * (q : ℂ)) /
        ((d : ℂ) + Complex.I * (ranadaS x y z t : ℂ))‖ ≤ 256 / r := by
    have hd := (hS.trans (le_abs_self _)).trans (abs_second_le_norm_pair d (ranadaS x y z t))
    have hdpos := (show 0 < r ^ 4 / 64 by positivity).trans_le hd
    rw [norm_div, div_le_iff₀ hdpos]
    calc
      _ ≤ 4 * r ^ 3 := (norm_of_real_pair_le p q).trans (by linarith)
      _ = (256 / r) * (r ^ 4 / 64) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  exact ⟨hquot _ _ _ hQ hR, hquot _ _ _ hP hQ⟩

/-- Both explicit scalars tend to zero at spatial infinity at every fixed
time. The norm refers to ordinary Euclidean radius. -/
theorem tendsto_ranada_scalars_at_infinity (t : ℝ) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin 3) => ranadaEta (s 0) (s 1) (s 2) t)
      (cobounded _) (𝓝 0) ∧
    Tendsto (fun s : EuclideanSpace ℝ (Fin 3) => ranadaZeta (s 0) (s 1) (s 2) t)
      (cobounded _) (𝓝 0) := by
  let S := EuclideanSpace ℝ (Fin 3)
  have hnorm := tendsto_norm_cobounded_atTop (E := S)
  have hmajor : Tendsto (fun s : S => 256 / ‖s‖) (cobounded _) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hnorm).const_mul 256
  have hbound : ∀ᶠ s : S in cobounded S,
      ‖ranadaEta (s 0) (s 1) (s 2) t‖ ≤ 256 / ‖s‖ ∧
      ‖ranadaZeta (s 0) (s 1) (s 2) t‖ ≤ 256 / ‖s‖ := by
    filter_upwards [hnorm.eventually_ge_atTop (4 * (1 + |t|))] with s hs
    exact ranada_scalars_norm_le _ _ _ _ _ hs
      (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three])
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hbound.mono fun _ h => h.1) hmajor),
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hbound.mono fun _ h => h.2) hmajor)⟩

/-- The actual initial magnetic potential in the global smooth gauge has
exact squared length `(2π)⁻² (1 + r²)⁻²`. -/
theorem initial_magnetic_potential_squared (x y z : ℝ) :
    dot3 (ranadaInitialPotential x y z) (ranadaInitialPotential x y z) =
      (1 / (2 * Real.pi * hopfScale x y z)) ^ 2 := by
  calc
    _ = (-1 / (2 * Real.pi) / hopfScale x y z ^ 2) ^ 2 *
        dot3 (initialMagneticDirection x y z) (initialMagneticDirection x y z) := by
      simp only [ranadaInitialPotential, dot3]
      ring
    _ = _ := by
      rw [initial_magnetic_direction_length]
      field_simp [(hopf_scale_pos x y z).ne', Real.pi_ne_zero]

/-- The Cartesian coefficients of the global initial potential are each
bounded by its exact Euclidean length. -/
theorem abs_initial_magnetic_potential_le (x y z : ℝ) (j : Fin 3) :
    |ranadaInitialPotential x y z j| ≤ 1 / (2 * Real.pi * hopfScale x y z) := by
  have hp : 0 ≤ 1 / (2 * Real.pi * hopfScale x y z) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (hopf_scale_pos _ _ _).le)
  apply (sq_le_sq₀ (abs_nonneg _) hp).mp
  rw [sq_abs, ← initial_magnetic_potential_squared]
  have hsum : ranadaInitialPotential x y z j ^ 2 ≤
      ∑ i : Fin 3, ranadaInitialPotential x y z i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (ranadaInitialPotential x y z i)) (Finset.mem_univ j)
  simpa only [Fin.sum_univ_three, dot3, pow_two] using hsum

/-- The actual magnetic covector evaluated on a transported ray tangent
has the same quadratic decay bound as the initial gauge evaluated on
its initial tangent. The bound uses initial Cartesian coordinates. -/
theorem abs_transported_magnetic_potential_le (t : ℝ) (x u : ℝ × ℝ × ℝ) :
    |ranadaMagneticCovector t (batemanRay (-t) x) (fderiv ℝ (batemanRay (-t)) x u)| ≤
      (|u.1| + |u.2.1| + |u.2.2|) / (2 * Real.pi * hopfScale x.1 x.2.1 x.2.2) := by
  have h := fderiv_bateman_slice_inverse_comp_ray (-t) x
  have hi := DFunLike.congr_fun h u
  have hx : (batemanSliceHomeomorph (-t)).symm (batemanRay (-t) x) = x :=
    (batemanSliceHomeomorph (-t)).symm_apply_apply x
  unfold ranadaMagneticCovector
  dsimp only
  rw [hx]
  change |ranadaInitialCovector x
      (((fderiv ℝ (batemanSliceHomeomorph (-t)).symm (batemanRay (-t) x)).comp
        (fderiv ℝ (batemanRay (-t)) x)) u)| ≤ _
  rw [hi, ranadaInitialCovector_apply]
  let a := ranadaInitialPotential x.1 x.2.1 x.2.2
  let R := 2 * Real.pi * hopfScale x.1 x.2.1 x.2.2
  have hprod (j : Fin 3) (v : ℝ) : |a j * v| ≤ |v| / R := by
    rw [abs_mul, div_eq_mul_inv, mul_comm |v|]
    have hj := abs_initial_magnetic_potential_le x.1 x.2.1 x.2.2 j
    rw [one_div] at hj
    exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  change |a 0 * u.1 + a 1 * u.2.1 + a 2 * u.2.2| ≤ _
  calc
    _ ≤ (|a 0 * u.1| + |a 1 * u.2.1|) + |a 2 * u.2.2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [add_div, add_div]
      exact add_le_add (add_le_add (hprod 0 _) (hprod 1 _)) (hprod 2 _)

/-- In every time slice a fixed initial Cartesian tangent can be
transported by the ray differential. The corresponding evaluation
of the actual magnetic covector tends to zero at ray infinity. -/
theorem tendsto_transported_magnetic_potential_at_infinity (t : ℝ) (u : ℝ × ℝ × ℝ) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin 3) => ranadaMagneticCovector t
      (batemanRay (-t) (s 0, s 1, s 2)) (fderiv ℝ (batemanRay (-t)) (s 0, s 1, s 2) u))
      (cobounded _) (𝓝 0) := by
  let S := EuclideanSpace ℝ (Fin 3)
  let c := (|u.1| + |u.2.1| + |u.2.2|) / (2 * Real.pi)
  have hn := tendsto_norm_cobounded_atTop (E := S)
  have hs : Tendsto (fun s : S => ‖s‖ ^ 2) (cobounded _) atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hn
  have hd := tendsto_atTop_add_const_left _ (1 : ℝ) hs
  have hmajor : Tendsto (fun s : S => c / (1 + ‖s‖ ^ 2)) (cobounded _) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hd).const_mul c
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun s => ?_) hmajor
  rw [Real.norm_eq_abs]
  have h := abs_transported_magnetic_potential_le t (s 0, s 1, s 2) u
  have hscale : hopfScale (s 0) (s 1) (s 2) = 1 + ‖s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hopfScale]
    ring
  simpa only [c, div_div, hscale] using h

/-- The electromagnetic energy density, with the usual factor one half.
The field decomposition identifies the sum with `|E|² + |B|²`. -/
def ranadaElectromagneticEnergyDensity (t : ℝ) (s : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ j : Fin 3, Complex.normSq (ranadaField (s 0) (s 1) (s 2) t j)) / 2

/-- The positive radial envelope used for the total energy bound. -/
def ranadaEnergyEnvelope (s : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 / (1 + ‖s‖ ^ 2) ^ 4

/-- The energy envelope is integrable in three dimensions. -/
theorem integrable_ranadaEnergyEnvelope : Integrable ranadaEnergyEnvelope := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 8 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have h := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hdim
  refine h.congr (Eventually.of_forall fun s => ?_)
  have hbase : 0 ≤ 1 + ‖s‖ ^ 2 := by positivity
  have hexp : -(8 : ℝ) / 2 = -(4 : ℝ) := by norm_num
  change (1 + ‖s‖ ^ 2) ^ (-(8 : ℝ) / 2) = _
  rw [hexp, Real.rpow_neg hbase]
  change ((1 + ‖s‖ ^ 2) ^ ((4 : ℕ) : ℝ))⁻¹ = _
  rw [Real.rpow_natCast, ranadaEnergyEnvelope, one_div]

/-- The squared modulus of the Bateman conversion factor, expressed
using the exact printed Rañada prefactor including its factor of `i`. -/
theorem ranada_bateman_prefactor_normSq :
    Complex.normSq (Complex.I / (2 * (Real.pi : ℂ))) =
      4 * Complex.normSq (1 / (4 * (Real.pi : ℂ) * Complex.I)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : Complex.I / (2 * (Real.pi : ℂ)) =
      (-2 : ℂ) * (1 / (4 * (Real.pi : ℂ) * Complex.I)) := by
    field_simp [hπ, Complex.I_ne_zero]
    linear_combination 4 * Complex.I_sq
  rw [he, Complex.normSq_mul]
  norm_num [Complex.normSq_apply]

/-- The total electromagnetic energy on every fixed real-time slice is
finite and bounded by an explicit coefficient times an integrable
time-independent radial envelope. -/
theorem ranada_finite_energy_bound (t : ℝ) :
    Integrable (ranadaElectromagneticEnergyDensity t) ∧
      (∫ s, ranadaElectromagneticEnergyDensity t s) ≤
        (6 * Complex.normSq (1 / (4 * (Real.pi : ℂ) * Complex.I)) *
          (14745600 * (1 + t ^ 2) ^ 12)) * (∫ s, ranadaEnergyEnvelope s) := by
  let C := 6 * Complex.normSq (1 / (4 * (Real.pi : ℂ) * Complex.I)) *
    (14745600 * (1 + t ^ 2) ^ 12)
  have hInt : Integrable (ranadaElectromagneticEnergyDensity t) :=
    (integrable_finsetSum Finset.univ fun j _ => integrable_normSq_ranada_field t j).div_const 2
  refine ⟨hInt, ?_⟩
  change (∫ s, ranadaElectromagneticEnergyDensity t s) ≤ C * (∫ s, ranadaEnergyEnvelope s)
  rw [← integral_const_mul]
  apply integral_mono hInt (integrable_ranadaEnergyEnvelope.const_mul C)
  intro s
  have hs : 1 + ‖s‖ ^ 2 = 1 + (s 0) ^ 2 + (s 1) ^ 2 + (s 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  have h := Finset.sum_le_sum fun (j : Fin 3) (_ : j ∈ Finset.univ) =>
    normSq_ranada_field_le (s 0) (s 1) (s 2) t j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change _ ≤ C * ranadaEnergyEnvelope s
  simp only [ranadaElectromagneticEnergyDensity, ranadaEnergyEnvelope, hs, C]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [ranada_bateman_prefactor_normSq] at h
  convert h using 1
  ring

end Qatlib.Papers.KnottedLight08.HopfField
