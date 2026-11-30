/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.NullLinking.CompactifiedAxes
public import Qatlib.Papers.KnottedLight08.NullLinking.HopfLinkWinding
public import Qatlib.Papers.KnottedLight08.NullLinking.ElectricLinking

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Oriented linking of the compactified zero fibers

[IrvineBouwmeester2008KnottedLight], Eq. (2) and Fig. 1,
[DOI](https://doi.org/10.1038/nphys1056).
An ambient stereographic chart, preceded by inverse ray transport,
identifies the two literal field-line components with circles in the
unit sphere in two complex coordinates. The chart uses conjugated
homogeneous labels so increasing common phase follows the physical
field. Linking is computed by meridian winding in this sphere and by
the Euclidean Gauss integral in a chart with its omitted point off both
components.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.KnottedLight08.NullLinking
open Qatlib.Papers.KnottedLight08.NullLinking

open Complex (I normSq)
open Filter Set Topology
open Qatlib.Papers.KnotLight13.TorusFamily
  (batemanRay batemanSliceHomeomorph batemanRay_injective det_bateman_ray_pos contDiff_bateman_ray)
open Qatlib.Papers.KnottedLight08.HopfField

local notation "Space" => ℝ × ℝ × ℝ
local notation "∞" => OnePoint.infty

/-- The unit three-sphere in the two complex Hopf coordinates. -/
def hopfUnitSphere : Set (ℂ × ℂ) := {p | normSq p.1 + normSq p.2 = 1}

/-- The initial stereographic scale is half the squared radius plus one half. -/
private def initialScale (s : Space) : ℝ := (s.1 ^ 2 + s.2.1 ^ 2 + s.2.2 ^ 2 + 1) / 2

/-- The stereographic scale is strictly positive on the physical slice. -/
private theorem initialScale_pos (s : Space) : 0 < initialScale s := by
  unfold initialScale
  positivity

/-- The initial coordinates conjugate both homogeneous magnetic letters. -/
private def initialHopfCoordinates (s : Space) : ℂ × ℂ :=
  let A := initialScale s
  (⟨s.2.2 / A, s.2.1 / A⟩, ⟨s.1 / A, 1 / A - 1⟩)

/-- The Cartesian inverse uses the distance in the imaginary coordinate
from the omitted point. -/
private def hopfCartesianPoint (p : ℂ × ℂ) : Space :=
  let d := 1 + p.2.im
  (p.2.re / d, p.1.im / d, p.1.re / d)

/-- The stereographic coordinates lie on the unit sphere. -/
private theorem initialHopfCoordinates_unit (s : Space) :
    initialHopfCoordinates s ∈ hopfUnitSphere := by
  rcases s with ⟨x, y, z⟩
  change normSq ⟨z / _, y / _⟩ + normSq ⟨x / _, 1 / _ - 1⟩ = 1
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [← sq]
  field_simp [(initialScale_pos (x, y, z)).ne']
  simp only [initialScale]
  ring

/-- The inverse recovers every finite point. -/
private theorem hopfCartesianPoint_initialHopfCoordinates (s : Space) :
    hopfCartesianPoint (initialHopfCoordinates s) = s := by
  have hd := (initialScale_pos s).ne'
  simp only [hopfCartesianPoint, initialHopfCoordinates, add_comm (1 : ℝ),
    sub_add_cancel, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hd, Prod.mk.eta]

/-- On the unit sphere the stereographic denominator is positive off
the omitted point. -/
private theorem hopf_gap_pos (p : ℂ × ℂ) (hp : p ∈ hopfUnitSphere)
    (hne : p ≠ (0, -I)) : 0 < 1 + p.2.im := by
  change normSq p.1 + normSq p.2 = 1 at hp
  simp only [Complex.normSq_apply, ← sq] at hp
  by_contra! h
  have hi : p.2.im = -1 := by
    nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im, sq_nonneg p.2.re]
  rw [hi] at hp
  apply hne
  apply Prod.ext <;> apply Complex.ext <;> simp <;>
    nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im, sq_nonneg p.2.re]

/-- Every unit pair off the omitted point comes from its Cartesian inverse. -/
private theorem initialHopfCoordinates_hopfCartesianPoint (p : ℂ × ℂ)
    (hp : p ∈ hopfUnitSphere) (hne : p ≠ (0, -I)) :
    initialHopfCoordinates (hopfCartesianPoint p) = p := by
  let d := 1 + p.2.im
  have hd : 0 < d := hopf_gap_pos p hp hne
  change normSq p.1 + normSq p.2 = 1 at hp
  simp only [Complex.normSq_apply, ← sq] at hp
  have hA : initialScale (hopfCartesianPoint p) = 1 / d := by
    change ((p.2.re / d) ^ 2 + (p.1.im / d) ^ 2 + (p.1.re / d) ^ 2 + 1) / 2 = 1 / d
    field_simp [hd.ne']
    dsimp only [d]
    linear_combination hp
  let s := hopfCartesianPoint p
  change (⟨s.2.2 / initialScale s, s.2.1 / initialScale s⟩,
    ⟨s.1 / initialScale s, 1 / initialScale s - 1⟩) = p
  rw [show initialScale s = 1 / d from hA]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [s, hopfCartesianPoint, show 1 + p.2.im = d from rfl]
  all_goals field_simp [hd.ne']
  simp [d]

/-- The finite stereographic formula is continuous. -/
private theorem continuous_initialHopfCoordinates : Continuous initialHopfCoordinates := by
  have hx : Continuous (fun s : Space => s.1) := continuous_fst
  have hy : Continuous (fun s : Space => s.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun s : Space => s.2.2) := continuous_snd.comp continuous_snd
  have hA : Continuous initialScale :=
    (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2) |>.add continuous_const).div_const 2
  have hn (s : Space) := (initialScale_pos s).ne'
  have mkContinuous {a b : Space → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun s => (⟨a s, b s⟩ : ℂ)) := by
    convert (Complex.continuous_ofReal.comp ha).add
      ((Complex.continuous_ofReal.comp hb).mul
        (continuous_const : Continuous (fun _ : Space => I))) using 1
    funext s
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  exact (mkContinuous (hz.div hA hn) (hy.div hA hn)).prodMk
    (mkContinuous (hx.div hA hn) ((continuous_const.div hA hn).sub continuous_const))

/-- The initial stereographic embedding extended to the omitted point. -/
private def initialHopfChart : OnePoint Space ≃ₜ hopfUnitSphere := by
  let f (s : Space) : hopfUnitSphere :=
    ⟨initialHopfCoordinates s, initialHopfCoordinates_unit s⟩
  let n : hopfUnitSphere := ⟨(0, -I), by simp [hopfUnitSphere]⟩
  have hc : Continuous f := continuous_initialHopfCoordinates.subtype_mk _
  have hr : range f = {n}ᶜ := by
    ext p
    simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl⟩ h
      have hi := congrArg (fun p : hopfUnitSphere => p.val.2.im) h
      change 1 / initialScale s - 1 = (-I).im at hi
      simp only [Complex.neg_im, Complex.I_im] at hi
      linarith [one_div_pos.mpr (initialScale_pos s)]
    · intro h
      exact ⟨hopfCartesianPoint p, Subtype.ext
        (initialHopfCoordinates_hopfCartesianPoint p p.property (fun he => h (Subtype.ext he)))⟩
  have hi : IsEmbedding f := by
    have hcont : ContinuousOn (fun p : hopfUnitSphere => hopfCartesianPoint p) ({n}ᶜ) := by
      have hval : Continuous (Subtype.val : hopfUnitSphere → ℂ × ℂ) :=
        continuous_subtype_val
      have h₁ := Complex.continuous_re.comp (continuous_fst.comp hval)
      have h₂ := Complex.continuous_im.comp (continuous_fst.comp hval)
      have h₃ := Complex.continuous_re.comp (continuous_snd.comp hval)
      have h₄ := Complex.continuous_im.comp (continuous_snd.comp hval)
      have hd : Continuous (fun p : hopfUnitSphere => 1 + p.val.2.im) :=
        continuous_const.add h₄
      have hn (p : hopfUnitSphere) (hp : p ∈ ({n}ᶜ : Set hopfUnitSphere)) :
          1 + p.val.2.im ≠ 0 :=
        (hopf_gap_pos p p.property (fun h => hp (Subtype.ext h))).ne'
      exact (h₃.continuousOn.div hd.continuousOn hn).prodMk
        ((h₂.continuousOn.div hd.continuousOn hn).prodMk (h₁.continuousOn.div hd.continuousOn hn))
    let g (s : Space) : ({n}ᶜ : Set hopfUnitSphere) := ⟨f s, hr ▸ mem_range_self s⟩
    have hleft : Function.LeftInverse
        (fun p : ({n}ᶜ : Set hopfUnitSphere) => hopfCartesianPoint p.val) g :=
      hopfCartesianPoint_initialHopfCoordinates
    exact IsEmbedding.subtypeVal.comp
      (hleft.isEmbedding (continuousOn_iff_continuous_domRestrict.mp hcont) (hc.subtype_mk _))
  have hk : IsCompact hopfUnitSphere := by
    apply (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
    · exact isClosed_eq (Complex.continuous_normSq.comp continuous_fst |>.add
        (Complex.continuous_normSq.comp continuous_snd)) continuous_const
    · intro p hp
      change normSq p.1 + normSq p.2 = 1 at hp
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨by nlinarith [norm_nonneg p.1, sq_nonneg ‖p.2‖],
        by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖]⟩
  letI : CompactSpace hopfUnitSphere := isCompact_iff_compactSpace.mp hk
  exact OnePoint.equivOfIsEmbeddingOfRangeEq n f hi hr

/-- Undoing the reflected ray transport before stereographic projection
gives an ambient chart on every magnetic time slice. -/
@[no_expose] def magneticHopfChart (t : ℝ) : OnePoint Space ≃ₜ hopfUnitSphere :=
  (batemanSliceHomeomorph (-t)).symm.onePointCongr.trans initialHopfChart

/-- The electric ambient chart first applies the field's proper quarter-turn. -/
def electricHopfChart (t : ℝ) : OnePoint Space ≃ₜ hopfUnitSphere :=
  electricToMagnetic.toContinuousLinearEquiv.toHomeomorph.onePointCongr.trans
    (magneticHopfChart t)

/-- In the magnetic chart the spatial point at infinity has the
stereographic coordinates `(0, -i)`. -/
theorem magneticHopfChart_infty (t : ℝ) :
    (magneticHopfChart t ∞).val = (0, -I) := by
  rfl

/-- On the finite part of a magnetic slice the chart inverts the ray
and then applies the initial stereographic formula. -/
private theorem magneticHopfChart_ray (t : ℝ) (s : Space) :
    (magneticHopfChart t (↑(batemanRay (-t) s) : OnePoint Space)).val =
      initialHopfCoordinates s := by
  change (initialHopfChart (↑((batemanSliceHomeomorph (-t)).symm
    ((batemanSliceHomeomorph (-t)) s)) : OnePoint Space)).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Positive angles multiply both Hopf coordinates by the same phase. -/
def hopfPhasePoint (p : hopfUnitSphere) (θ : ℝ) : hopfUnitSphere :=
  ⟨phaseOrbit p.val (Circle.exp θ : Circle), by
    have h : normSq (Circle.exp θ : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    change normSq (_ * p.val.1) + normSq (_ * p.val.2) = 1
    rw [Complex.normSq_mul, Complex.normSq_mul, h, one_mul, one_mul]
    exact p.property⟩

/-- Each positive phase curve starts at its chosen base point. -/
theorem hopfPhasePoint_zero (p : hopfUnitSphere) : hopfPhasePoint p 0 = p := by
  apply Subtype.ext
  simp [hopfPhasePoint, phaseOrbit]

/-- In the initial chart both conjugated homogeneous letters have the
same positive scale factor. -/
private theorem initial_letters (x y z : ℝ) :
    let p := initialHopfCoordinates (x, y, z)
    let A : ℂ := (initialScale (x, y, z) : ℝ)
    star (etaNum x y z 0) = A ^ 2 * p.1 ∧
      star (etaDen x y z 0) = A ^ 2 * p.2 := by
  have hA : ranadaA x y z 0 = initialScale (x, y, z) := ranadaA_t_zero x y z
  have hd := (initialScale_pos (x, y, z)).ne'
  dsimp only [etaNum, etaDen, ranadaP, ranadaQ, ranadaR, ranadaS, mul_zero,
    zero_mul, add_zero, sub_zero, zero_sub, hA]
  constructor <;> apply Complex.ext <;>
    simp [initialHopfCoordinates, pow_two, Complex.mul_re, Complex.mul_im, hA]
  all_goals field_simp [hd]
  all_goals ring

/-- A point in the initial slice has the specified physical label
exactly when its chart coordinates satisfy the conjugated line equation. -/
private theorem mem_initial_magneticFiber_iff (s : Space) (w : ℂ) :
    s ∈ magneticFiberAt 0 w ↔
      (initialHopfCoordinates s).1 = star w * (initialHopfCoordinates s).2 := by
  rcases s with ⟨x, y, z⟩
  obtain ⟨hnum, hden⟩ := initial_letters x y z
  let p := initialHopfCoordinates (x, y, z)
  let A : ℂ := (initialScale (x, y, z) : ℝ)
  change star (etaNum x y z 0) = A ^ 2 * p.1 at hnum
  change star (etaDen x y z 0) = A ^ 2 * p.2 at hden
  have ha : A ^ 2 ≠ 0 := pow_ne_zero _ (by
    change ((initialScale (x, y, z) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (initialScale_pos (x, y, z)).ne')
  have hnd : etaDen x y z 0 ≠ 0 ↔ p.2 ≠ 0 := by
    have he : star (etaDen x y z 0) ≠ 0 ↔ p.2 ≠ 0 := by
      rw [hden]
      exact ⟨fun h hp => h (by simp [hp]), mul_ne_zero ha⟩
    simpa using he
  change (etaDen x y z 0 ≠ 0 ∧ ranadaEta x y z 0 = w) ↔ p.1 = star w * p.2
  rw [ranadaEta_def]
  have hcross : etaNum x y z 0 = w * etaDen x y z 0 ↔ p.1 = star w * p.2 := by
    rw [← star_inj (x := etaNum x y z 0) (y := w * etaDen x y z 0), star_mul', hnum, hden,
      mul_left_comm (star w), mul_right_inj' ha]
  constructor
  · rintro ⟨hn, he⟩
    exact hcross.mp ((div_eq_iff hn).mp he)
  · intro he
    have hp : p.2 ≠ 0 := by
      intro hz
      have hunit := initialHopfCoordinates_unit (x, y, z)
      change normSq p.1 + normSq p.2 = 1 at hunit
      simp [hz, he] at hunit
    have hn := hnd.mpr hp
    exact ⟨hn, (div_eq_iff hn).mpr (hcross.mpr he)⟩

/-- The chart equation for a finite point on the literal magnetic fiber. -/
theorem mem_magneticFiberAt_iff_hopf (t : ℝ) (w : ℂ) (s : Space) :
    s ∈ magneticFiberAt t w ↔
      let p := (magneticHopfChart t (s : OnePoint Space)).val
      p.1 = star w * p.2 := by
  obtain ⟨q, rfl⟩ := (batemanSliceHomeomorph (-t)).surjective s
  change batemanRay (-t) q ∈ magneticFiberAt t w ↔
    (magneticHopfChart t (↑(batemanRay (-t) q) : OnePoint Space)).val.1 =
      star w * (magneticHopfChart t (↑(batemanRay (-t) q) : OnePoint Space)).val.2
  rw [magneticHopfChart_ray, ← magnetic_fiber_at_eq_reflected_ray_image]
  exact ⟨fun ⟨r, hr, he⟩ => mem_initial_magneticFiber_iff q w |>.mp
      ((batemanRay_injective (-t) he) ▸ hr),
    fun h => ⟨q, (mem_initial_magneticFiber_iff q w).mpr h, rfl⟩⟩

/-- The electric field uses the same chart equation with the quarter-turned label. -/
theorem mem_electricFiberAt_iff_hopf (t : ℝ) (w : ℂ) (s : Space) :
    s ∈ electricFiberAt t w ↔
      let p := (electricHopfChart t (s : OnePoint Space)).val
      p.1 = star (-I * w) * p.2 := by
  exact (mem_electricFiberAt_iff t w s).trans (mem_magneticFiberAt_iff_hopf t _ _)

/-- The actual compactification is the closure of the finite physical
points in the ambient one-point compactification. -/
def compactifiedFiber (F : Set Space) : Set (OnePoint Space) :=
  closure (((↑) : Space → OnePoint Space) '' F)

/-- Closing a compact finite fiber leaves exactly its finite points. -/
private theorem compactifiedFiber_of_isCompact {F : Set Space} (h : IsCompact F) :
    compactifiedFiber F = ((↑) : Space → OnePoint Space) '' F :=
  (h.image OnePoint.continuous_coe).isClosed.closure_eq

/-- Closing a proper line adds precisely the common spatial infinity. -/
private theorem compactifiedFiber_of_line {f : ℝ → Space} (h : IsClosedEmbedding f) :
    compactifiedFiber (range f) = insert ∞ (((↑) : Space → OnePoint Space) '' range f) := by
  rw [compactifiedFiber, closure_coe_image_eq_range_onePoint_line h]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    induction q using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe q => exact Or.inr ⟨f q, mem_range_self q, rfl⟩
  · rintro (rfl | ⟨s, ⟨q, rfl⟩, rfl⟩)
    · exact ⟨∞, rfl⟩
    · exact ⟨(q : OnePoint ℝ), rfl⟩

/-- The transported magnetic axis closes by adjoining precisely infinity. -/
theorem compactified_magnetic_zero_fiber (t : ℝ) :
    compactifiedFiber (magneticFiberAt t 0) =
      insert ∞ (((↑) : Space → OnePoint Space) '' magneticFiberAt t 0) := by
  rw [magnetic_zero_fiber_eq_reflected_axis]
  exact compactifiedFiber_of_line (closedEmbedding_reflected_axis t)

/-- The rotated electric axis also closes by adjoining precisely infinity. -/
theorem compactified_electric_zero_fiber (t : ℝ) :
    compactifiedFiber (electricFiberAt t 0) =
      insert ∞ (((↑) : Space → OnePoint Space) '' electricFiberAt t 0) := by
  rw [electric_zero_fiber_eq_reflected_axis]
  exact compactifiedFiber_of_line
    (electricToMagnetic.symm.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.comp
      (closedEmbedding_reflected_axis t))

/-- The actual magnetic zero closure is exactly the first-coordinate
zero circle in the ambient chart, including the omitted finite-chart point. -/
theorem mem_compactified_magnetic_zero_iff (t : ℝ) (s : OnePoint Space) :
    s ∈ compactifiedFiber (magneticFiberAt t 0) ↔ (magneticHopfChart t s).val.1 = 0 := by
  rw [compactified_magnetic_zero_fiber]
  induction s using OnePoint.rec with
  | infty => simp [magneticHopfChart_infty]
  | coe s =>
    simpa [OnePoint.coe_ne_infty, OnePoint.coe_injective.eq_iff] using
      mem_magneticFiberAt_iff_hopf t 0 s

/-- The actual electric zero closure is the first-coordinate zero
circle in its rotated ambient chart. -/
theorem mem_compactified_electric_zero_iff (t : ℝ) (s : OnePoint Space) :
    s ∈ compactifiedFiber (electricFiberAt t 0) ↔ (electricHopfChart t s).val.1 = 0 := by
  rw [compactified_electric_zero_fiber]
  induction s using OnePoint.rec with
  | infty =>
    change ∞ ∈ insert ∞ _ ↔ (magneticHopfChart t ∞).val.1 = 0
    simp [magneticHopfChart_infty]
  | coe s =>
    simpa [OnePoint.coe_ne_infty, OnePoint.coe_injective.eq_iff] using
      mem_electricFiberAt_iff_hopf t 0 s

/-- A Cartesian pair of nonzero squared length gives a nonzero complex label. -/
private theorem complexLabel_ne_zero (u v : ℝ) (hd : 0 < u ^ 2 + v ^ 2) :
    (u : ℂ) + I * (v : ℂ) ≠ 0 := by
  intro h
  have hu := congrArg Complex.re h
  have hv := congrArg Complex.im h
  simp [Complex.mul_re] at hu
  simp [Complex.mul_im] at hv
  simp [hu, hv] at hd

/-- A compactified nonzero finite magnetic fiber satisfies its
conjugated label equation even when tested at spatial infinity. -/
theorem mem_compactified_magnetic_fiber_iff (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2)
    (s : OnePoint Space) :
    s ∈ compactifiedFiber (magneticFiberAt t ((u : ℂ) + I * (v : ℂ))) ↔
      let p := (magneticHopfChart t s).val
      p.1 = star ((u : ℂ) + I * (v : ℂ)) * p.2 := by
  rw [compactifiedFiber_of_isCompact (magnetic_fiber_at_isCompact u v t hd)]
  induction s using OnePoint.rec with
  | infty =>
    have h := star_eq_zero.not.mpr (complexLabel_ne_zero u v hd)
    simp only [magneticHopfChart_infty, Set.mem_image, OnePoint.coe_ne_infty, and_false,
      exists_false, false_iff]
    exact (mul_ne_zero h (neg_ne_zero.mpr Complex.I_ne_zero)).symm
  | coe s =>
    simpa [OnePoint.coe_injective.eq_iff] using
      mem_magneticFiberAt_iff_hopf t ((u : ℂ) + I * (v : ℂ)) s

/-- The compactified electric fibers are mapped to the compactified
magnetic fibers by the ambient quarter-turn. -/
theorem mem_compactified_electric_fiber_iff (t : ℝ) (w : ℂ) (s : OnePoint Space) :
    s ∈ compactifiedFiber (electricFiberAt t w) ↔
      electricToMagnetic.toContinuousLinearEquiv.toHomeomorph.onePointCongr s ∈
        compactifiedFiber (magneticFiberAt t (-I * w)) := by
  let e := electricToMagnetic.toContinuousLinearEquiv.toHomeomorph.onePointCongr
  have h : e '' (((↑) : Space → OnePoint Space) '' electricFiberAt t w) =
      ((↑) : Space → OnePoint Space) '' magneticFiberAt t (-I * w) := by
    rw [Set.image_image]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨electricToMagnetic q, (mem_electricFiberAt_iff t w q).mp hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨electricToMagnetic.symm q, (mem_electricFiberAt_iff t w _).mpr ?_, ?_⟩
      · simpa only [LinearEquiv.apply_symm_apply] using hq
      · change (↑(electricToMagnetic (electricToMagnetic.symm q)) : OnePoint Space) = _
        rw [LinearEquiv.apply_symm_apply]
  change _ ↔ e s ∈ _
  rw [compactifiedFiber, compactifiedFiber, ← h, ← e.image_closure]
  exact (e.injective.mem_set_image).symm

/-- Distinct chart lines have empty intersection with the zero line
on the unit sphere. -/
private theorem hopf_label_disjoint_zero {p : hopfUnitSphere} {w : ℂ} (h : w ≠ 0)
    (hlabel : p.val.1 = w * p.val.2) (hzero : p.val.1 = 0) : False := by
  have hsecond : p.val.2 = 0 :=
    (mul_eq_zero.mp (hlabel.symm.trans hzero)).resolve_left h
  have hu := p.property
  change normSq p.val.1 + normSq p.val.2 = 1 at hu
  simp [hzero, hsecond] at hu

/-- A finite nonzero magnetic fiber and the compactified magnetic zero
fiber are disjoint as subsets of the physical compactification. -/
theorem disjoint_compactified_magnetic_zero (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2) :
    Disjoint (compactifiedFiber (magneticFiberAt t 0))
      (compactifiedFiber (magneticFiberAt t ((u : ℂ) + I * (v : ℂ)))) := by
  apply Set.disjoint_left.mpr
  intro s hzero hfinite
  apply hopf_label_disjoint_zero (p := magneticHopfChart t s) (w := star ((u : ℂ) + I * (v : ℂ)))
  · exact star_eq_zero.not.mpr (complexLabel_ne_zero u v hd)
  · exact (mem_compactified_magnetic_fiber_iff u v t hd s).mp hfinite
  · exact (mem_compactified_magnetic_zero_iff t s).mp hzero

/-- A finite nonzero electric fiber is disjoint from the actual
compactified electric zero fiber. -/
theorem disjoint_compactified_electric_zero (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2) :
    Disjoint (compactifiedFiber (electricFiberAt t 0))
      (compactifiedFiber (electricFiberAt t ((u : ℂ) + I * (v : ℂ)))) := by
  apply Set.disjoint_left.mpr
  intro s hzero hfinite
  have hd' : 0 < v ^ 2 + (-u) ^ 2 := by simpa [add_comm] using hd
  have hz := (mem_compactified_electric_fiber_iff t 0 s).mp hzero
  have hf := (mem_compactified_electric_fiber_iff t _ s).mp hfinite
  rw [mul_zero] at hz
  rw [rotated_electric_label] at hf
  exact Set.disjoint_left.mp (disjoint_compactified_magnetic_zero v (-u) t hd') hz hf

/-- The phase loop lifted to the actual spatial compactification. -/
def compactifiedPhaseLoop (chart : OnePoint Space ≃ₜ hopfUnitSphere) (s : OnePoint Space)
    (θ : ℝ) : OnePoint Space :=
  chart.symm (hopfPhasePoint (chart s) θ)

/-- The meridian coordinate of the zero fiber is the first complex
coordinate, pulled back to the physical compactification. -/
def zeroFiberMeridian (chart : OnePoint Space ≃ₜ hopfUnitSphere) (s : OnePoint Space) : ℂ :=
  (chart s).val.1

/-- The whole phase orbit is traversed by real angles, with the
projective equation expressed in the ambient sphere. -/
private theorem mem_range_compactifiedPhaseLoop (chart : OnePoint Space ≃ₜ hopfUnitSphere)
    (s q : OnePoint Space) :
    q ∈ range (compactifiedPhaseLoop chart s) ↔ (chart q).val ∈ unitHopfFiber (chart s).val := by
  rw [mem_unitHopfFiber_iff _ _ (chart s).property]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨(Circle.exp θ : ℂ), ?_, ?_⟩
    · rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    · simp [compactifiedPhaseLoop, hopfPhasePoint]
  · rintro ⟨a, ha, h⟩
    let c : Circle := ⟨a, by
      change a ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      rw [Complex.normSq_eq_norm_sq] at ha
      nlinarith [norm_nonneg a]⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective c
    refine ⟨θ, chart.injective ?_⟩
    rw [compactifiedPhaseLoop, chart.apply_symm_apply]
    apply Subtype.ext
    simpa only [hopfPhasePoint, hθ] using h

/-- Unit pairs satisfying the same finite chart label form the full
projective fiber through either pair. -/
private theorem unitHopfFiber_iff_of_label {p q : hopfUnitSphere} {w : ℂ}
    (hp : p.val.1 = w * p.val.2) :
    q.val ∈ unitHopfFiber p.val ↔ q.val.1 = w * q.val.2 := by
  have hne : p.val.2 ≠ 0 := by
    intro h
    have hu := p.property
    change normSq p.val.1 + normSq p.val.2 = 1 at hu
    simp [hp, h] at hu
  change (_ ∧ _) ↔ _
  rw [and_iff_right (show normSq q.val.1 + normSq q.val.2 = 1 from q.property)]
  rw [hp, ← mul_assoc q.val.2 w, mul_comm q.val.2 w, mul_left_inj' hne]

/-- The pulled-back magnetic phase loop through any point of the
compactified zero fiber covers exactly that actual closed fiber. -/
theorem range_magnetic_zero_phase (t : ℝ) (s : OnePoint Space)
    (hs : s ∈ compactifiedFiber (magneticFiberAt t 0)) :
    range (compactifiedPhaseLoop (magneticHopfChart t) s) =
      compactifiedFiber (magneticFiberAt t 0) := by
  ext q
  rw [mem_range_compactifiedPhaseLoop, mem_compactified_magnetic_zero_iff]
  simpa using unitHopfFiber_iff_of_label (p := magneticHopfChart t s)
    (q := magneticHopfChart t q) (w := 0)
    (by simpa using (mem_compactified_magnetic_zero_iff t s).mp hs)

/-- The pulled-back electric phase loop through any zero-fiber point
covers exactly the actual closed electric zero fiber. -/
theorem range_electric_zero_phase (t : ℝ) (s : OnePoint Space)
    (hs : s ∈ compactifiedFiber (electricFiberAt t 0)) :
    range (compactifiedPhaseLoop (electricHopfChart t) s) =
      compactifiedFiber (electricFiberAt t 0) := by
  ext q
  rw [mem_range_compactifiedPhaseLoop, mem_compactified_electric_zero_iff]
  simpa using unitHopfFiber_iff_of_label (p := electricHopfChart t s)
    (q := electricHopfChart t q) (w := 0)
    (by simpa using (mem_compactified_electric_zero_iff t s).mp hs)

/-- The companion magnetic phase loop also covers the full literal fiber. -/
theorem range_magnetic_fiber_phase (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2) (s : OnePoint Space)
    (hs : s ∈ compactifiedFiber (magneticFiberAt t ((u : ℂ) + I * (v : ℂ)))) :
    range (compactifiedPhaseLoop (magneticHopfChart t) s) =
      compactifiedFiber (magneticFiberAt t ((u : ℂ) + I * (v : ℂ))) := by
  ext q
  rw [mem_range_compactifiedPhaseLoop, mem_compactified_magnetic_fiber_iff u v t hd]
  exact unitHopfFiber_iff_of_label ((mem_compactified_magnetic_fiber_iff u v t hd s).mp hs)

/-- The companion electric phase loop covers the full literal rotated fiber. -/
theorem range_electric_fiber_phase (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2) (s : OnePoint Space)
    (hs : s ∈ compactifiedFiber (electricFiberAt t ((u : ℂ) + I * (v : ℂ)))) :
    range (compactifiedPhaseLoop (electricHopfChart t) s) =
      compactifiedFiber (electricFiberAt t ((u : ℂ) + I * (v : ℂ))) := by
  have hd' : 0 < v ^ 2 + (-u) ^ 2 := by simpa [add_comm] using hd
  ext q
  rw [mem_range_compactifiedPhaseLoop, mem_compactified_electric_fiber_iff,
    rotated_electric_label, mem_compactified_magnetic_fiber_iff v (-u) t hd']
  have hm := (mem_compactified_electric_fiber_iff t _ s).mp hs
  rw [rotated_electric_label] at hm
  exact unitHopfFiber_iff_of_label ((mem_compactified_magnetic_fiber_iff v (-u) t hd' _).mp hm)

/-- The normalized winding of the actual companion loop in the
meridian coordinate of the compactified zero fiber. -/
def compactifiedZeroLinking (chart : OnePoint Space ≃ₜ hopfUnitSphere)
    (s : OnePoint Space) : ℝ :=
  let m := zeroFiberMeridian chart ∘ compactifiedPhaseLoop chart s
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv m θ / m θ).im

/-- The meridian trace on an actual loop is the standard determinant
trace in sphere coordinates, with reference pair `(0, 1)`. -/
theorem zeroFiberMeridian_compactifiedPhaseLoop (chart : OnePoint Space ≃ₜ hopfUnitSphere)
    (s : OnePoint Space) :
    zeroFiberMeridian chart ∘ compactifiedPhaseLoop chart s =
      fiberDeterminantLoop (0, 1) (chart s).val := by
  funext θ
  simp [zeroFiberMeridian, compactifiedPhaseLoop, hopfPhasePoint, fiberDeterminantLoop,
    fiberDeterminant, Circle.coe_exp]

/-- The meridian winding of any orbit off the chart's zero circle is one. -/
private theorem compactifiedZeroLinking_eq_one (chart : OnePoint Space ≃ₜ hopfUnitSphere)
    (s : OnePoint Space) (hs : zeroFiberMeridian chart s ≠ 0) :
    compactifiedZeroLinking chart s = 1 := by
  rw [compactifiedZeroLinking, zeroFiberMeridian_compactifiedPhaseLoop]
  apply hopf_determinant_winding_eq_one _ _ (chart s).property
  intro h
  apply hs
  simpa only [one_mul, mul_one, mul_zero, zeroFiberMeridian] using h.2

/-- The actual compactified magnetic zero fiber links each finite
nonzero magnetic fiber once, for any base point and time. -/
theorem compactified_magnetic_zero_linking_eq_one (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2)
    (s : OnePoint Space) (hs : s ∈ compactifiedFiber (magneticFiberAt t ((u : ℂ) + I * (v : ℂ)))) :
    compactifiedZeroLinking (magneticHopfChart t) s = 1 := by
  apply compactifiedZeroLinking_eq_one
  intro hz
  exact Set.disjoint_left.mp (disjoint_compactified_magnetic_zero u v t hd)
    ((mem_compactified_magnetic_zero_iff t s).mpr hz) hs

/-- The actual compactified electric zero fiber links each finite
nonzero electric fiber once, for any base point and time. -/
theorem compactified_electric_zero_linking_eq_one (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2)
    (s : OnePoint Space) (hs : s ∈ compactifiedFiber (electricFiberAt t ((u : ℂ) + I * (v : ℂ)))) :
    compactifiedZeroLinking (electricHopfChart t) s = 1 := by
  apply compactifiedZeroLinking_eq_one
  intro hz
  exact Set.disjoint_left.mp (disjoint_compactified_electric_zero u v t hd)
    ((mem_compactified_electric_zero_iff t s).mpr hz) hs

/-- The inverse chart sends the phase tangent to a positive multiple
of the initial physical field. -/
private theorem hasDerivAt_initial_phase (s : Space) :
    let p := initialHopfCoordinates s
    let A := initialScale s
    HasDerivAt (fun θ : ℝ => hopfCartesianPoint (phaseOrbit p (Circle.exp θ : ℂ)))
      ((2 * Real.pi * A ^ 3) • ranadaMagneticVector 0 s) 0 := by
  rcases s with ⟨x, y, z⟩
  dsimp only
  let A := initialScale (x, y, z)
  let p := initialHopfCoordinates (x, y, z)
  have hA : 0 < A := initialScale_pos (x, y, z)
  have he : HasDerivAt (fun θ : ℝ => (Circle.exp θ : ℂ)) I 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I
    simpa [Circle.coe_exp] using h.cexp
  have hcoord (a : ℂ) :
      HasDerivAt (fun θ : ℝ => ((Circle.exp θ : ℂ) * a).re) (-a.im) 0 ∧
        HasDerivAt (fun θ : ℝ => ((Circle.exp θ : ℂ) * a).im) a.re 0 := by
    have h := he.mul_const a
    exact ⟨by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_sub] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h,
      by
        simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, zero_add] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h⟩
  have hD := (hcoord p.2).2.const_add 1
  have hd : 1 + ((Circle.exp (0 : ℝ) : ℂ) * p.2).im ≠ 0 := by
    simpa [p, initialHopfCoordinates, A] using (one_div_pos.mpr hA).ne'
  have hx := (hcoord p.2).1.div hD hd
  have hy := (hcoord p.1).2.div hD hd
  have hz := (hcoord p.1).1.div hD hd
  have h := hx.prodMk (hy.prodMk hz)
  apply h.congr_deriv
  apply cartesianCoordinates.injective
  rw [map_smul]
  funext j
  have hs : hopfScale x y z = 2 * A := by
    simp only [hopfScale, A, initialScale]
    ring
  have hδ (j : Fin 3) :
      (cartesianCoordinates (ranadaMagneticVector 0 (x, y, z))) j =
        -2 * initialMagneticDirection x y z j / (Real.pi * hopfScale x y z ^ 3) := by
    unfold ranadaMagneticVector
    rw [LinearEquiv.apply_symm_apply]
    exact ranada_b_initial_re x y z j
  simp only [Pi.smul_apply, smul_eq_mul, hδ, hs]
  -- The quotient-rule tangent is half the negative polynomial direction.
  fin_cases j <;>
    simp [p, initialHopfCoordinates, initialMagneticDirection, cartesianCoordinates,
      show initialScale (x, y, z) = A from rfl] <;>
    field_simp [hA.ne', Real.pi_ne_zero]
  all_goals try simp only [A, initialScale]
  all_goals ring

/-- Inverse phase coordinates on the finite initial chart agree locally
with the compactified ambient inverse. -/
private theorem eventually_phase_initial_chart (s : Space) :
    ∀ᶠ θ in 𝓝 (0 : ℝ), initialHopfChart.symm (hopfPhasePoint ⟨initialHopfCoordinates s,
      initialHopfCoordinates_unit s⟩ θ) =
        (↑(hopfCartesianPoint (phaseOrbit (initialHopfCoordinates s) (Circle.exp θ : ℂ))) :
          OnePoint Space) := by
  let p : hopfUnitSphere := ⟨initialHopfCoordinates s, initialHopfCoordinates_unit s⟩
  have hcont : Continuous (fun θ : ℝ => (hopfPhasePoint p θ).val) :=
    ((continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const).prodMk
      ((continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const)
  have hn : (hopfPhasePoint p 0).val ≠ (0, -I) := by
    rw [hopfPhasePoint_zero]
    intro he
    have hi := congrArg (fun w : ℂ × ℂ => w.2.im) he
    change 1 / initialScale s - 1 = (-I).im at hi
    simp only [Complex.neg_im, Complex.I_im] at hi
    linarith only [hi, one_div_pos.mpr (initialScale_pos s)]
  filter_upwards [hcont.continuousAt.eventually_ne hn] with θ hθ
  apply initialHopfChart.injective
  rw [initialHopfChart.apply_symm_apply]
  apply Subtype.ext
  exact (initialHopfCoordinates_hopfCartesianPoint _ (hopfPhasePoint p θ).property hθ).symm

/-- At any finite magnetic point, the actual compactified phase loop
locally lifts to a regular curve following the physical magnetic field. -/
theorem magnetic_compactified_phase_orientation (t : ℝ) (s : Space) :
    ∃ (c : ℝ → Space) (μ : ℝ), 0 < μ ∧ μ • ranadaMagneticVector t s ≠ 0 ∧
      HasDerivAt c (μ • ranadaMagneticVector t s) 0 ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), compactifiedPhaseLoop (magneticHopfChart t) (s : OnePoint Space) θ =
        (c θ : OnePoint Space)) := by
  obtain ⟨q, rfl⟩ := (batemanSliceHomeomorph (-t)).surjective s
  change ∃ (c : ℝ → Space) (μ : ℝ), 0 < μ ∧
    μ • ranadaMagneticVector t (batemanRay (-t) q) ≠ 0 ∧ _ ∧ _
  let c₀ := fun θ : ℝ => hopfCartesianPoint (phaseOrbit (initialHopfCoordinates q)
    (Circle.exp θ : ℂ))
  have hc₀ : c₀ 0 = q := by
    simpa [c₀, phaseOrbit] using hopfCartesianPoint_initialHopfCoordinates q
  let F := batemanRay (-t)
  let D := fderiv ℝ F q
  let a := 2 * Real.pi * initialScale q ^ 3
  let d := LinearMap.det D.toLinearMap
  have ha : 0 < a := by dsimp [a]; have := initialScale_pos q; positivity
  have hd : 0 < d := det_bateman_ray_pos (-t) q
  have hF : HasFDerivAt F D (c₀ 0) := by
    rw [hc₀]
    exact ((contDiff_bateman_ray (-t)).differentiable (by simp) q).hasFDerivAt
  have hB : D (ranadaMagneticVector 0 q) = d • ranadaMagneticVector t (F q) :=
    reflected_ray_transports_magnetic_vector t q
  have hderiv := hF.comp_hasDerivAt 0 (hasDerivAt_initial_phase q)
  refine ⟨F ∘ c₀, a * d, mul_pos ha hd,
    smul_ne_zero (mul_pos ha hd).ne' (ranada_magnetic_vector_ne_zero _ _), ?_, ?_⟩
  · change HasDerivAt (F ∘ c₀) ((a * d) • ranadaMagneticVector t (F q)) 0
    simpa only [map_smul, hB, smul_smul] using hderiv
  · filter_upwards [eventually_phase_initial_chart q] with θ hθ
    have hq : magneticHopfChart t (↑(F q) : OnePoint Space) =
        ⟨initialHopfCoordinates q, initialHopfCoordinates_unit q⟩ :=
      Subtype.ext (magneticHopfChart_ray t q)
    change (magneticHopfChart t).symm
      (hopfPhasePoint (magneticHopfChart t (↑(F q) : OnePoint Space)) θ) = _
    rw [hq]
    change OnePoint.map F (initialHopfChart.symm _) = (↑(F (c₀ θ)) : OnePoint Space)
    rw [hθ, OnePoint.map_some]

/-- At any finite electric point, the inverse quarter-turn transports
the positive phase tangent to the actual electric field direction. -/
theorem electric_compactified_phase_orientation (t : ℝ) (s : Space) :
    ∃ (c : ℝ → Space) (μ : ℝ), 0 < μ ∧ μ • ranadaElectricVector t s ≠ 0 ∧
      HasDerivAt c (μ • ranadaElectricVector t s) 0 ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), compactifiedPhaseLoop (electricHopfChart t) (s : OnePoint Space) θ =
        (c θ : OnePoint Space)) := by
  obtain ⟨c, μ, hμ, hn, hc, hloop⟩ :=
    magnetic_compactified_phase_orientation t (electricToMagnetic s)
  let L := electricToMagnetic.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hB := ranadaMagneticVector_electricToMagnetic t s
  refine ⟨L ∘ c, μ, hμ, fun h => hn (by rw [hB, ← map_smul, h, map_zero]), ?_, ?_⟩
  · simpa only [hB, map_smul, show ∀ x : Space, L (electricToMagnetic x) = x from
      electricToMagnetic.symm_apply_apply] using L.hasFDerivAt.comp_hasDerivAt 0 hc
  · filter_upwards [hloop] with θ hθ
    change OnePoint.map electricToMagnetic.symm
      (compactifiedPhaseLoop (magneticHopfChart t)
        (↑(electricToMagnetic s) : OnePoint Space) θ) = _
    rw [hθ]
    rfl

/-- The complex-linear interchange of the sphere coordinates preserves
the common phase direction and exchanges the zero and pole circles. -/
def hopfCoordinateSwap : hopfUnitSphere ≃ₜ hopfUnitSphere where
  toFun p := ⟨p.val.swap, by
    change normSq p.val.2 + normSq p.val.1 = 1
    rw [add_comm]
    exact p.property⟩
  invFun p := ⟨p.val.swap, by
    change normSq p.val.2 + normSq p.val.1 = 1
    rw [add_comm]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk fun p => by
    change normSq p.val.2 + normSq p.val.1 = 1
    rw [add_comm]
    exact p.property
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk fun p => by
    change normSq p.val.2 + normSq p.val.1 = 1
    rw [add_comm]
    exact p.property

/-- The Gauss chart places both components in the finite part of a
magnetic slice by swapping the two sphere coordinates. -/
def zeroPairGaussChart (chart : OnePoint Space ≃ₜ hopfUnitSphere) (t : ℝ) :
    OnePoint Space ≃ₜ OnePoint Space :=
  (chart.trans hopfCoordinateSwap).trans (magneticHopfChart t).symm

/-- The magnetic chart of a Gauss-chart image is its swapped unit pair. -/
private theorem magneticHopfChart_gauss (chart : OnePoint Space ≃ₜ hopfUnitSphere)
    (t : ℝ) (s : OnePoint Space) :
    magneticHopfChart t (zeroPairGaussChart chart t s) = hopfCoordinateSwap (chart s) :=
  (magneticHopfChart t).apply_symm_apply _

/-- The Gauss chart intertwines positive phase on the entire
compactification, hence also the physical orientations at finite points. -/
theorem zeroPairGaussChart_phase (chart : OnePoint Space ≃ₜ hopfUnitSphere) (t : ℝ)
    (s : OnePoint Space) (θ : ℝ) :
    zeroPairGaussChart chart t (compactifiedPhaseLoop chart s θ) =
      compactifiedPhaseLoop (magneticHopfChart t) (zeroPairGaussChart chart t s) θ := by
  simp only [zeroPairGaussChart, Homeomorph.trans_apply, compactifiedPhaseLoop,
    Homeomorph.apply_symm_apply]
  congr 1

/-- The second-coordinate zero circle is precisely the finite
magnetic pole circle in the magnetic chart. -/
theorem mem_magnetic_pole_iff_hopf (t : ℝ) (s : OnePoint Space) :
    s ∈ range (fun θ => (↑(magneticPoleCircleAt t θ) : OnePoint Space)) ↔
      (magneticHopfChart t s).val.2 = 0 := by
  rw [← show ((↑) : Space → OnePoint Space) '' range (magneticPoleCircleAt t) =
      range (fun θ => (↑(magneticPoleCircleAt t θ) : OnePoint Space)) by
    rw [← Set.range_comp]; rfl]
  rw [range_magnetic_pole_circle_at]
  induction s using OnePoint.rec with
  | infty => simp [magneticHopfChart_infty, OnePoint.coe_ne_infty, Complex.I_ne_zero]
  | coe s =>
    simp only [Set.mem_image, OnePoint.coe_injective.eq_iff, exists_eq_right]
    obtain ⟨q, rfl⟩ := (batemanSliceHomeomorph (-t)).surjective s
    change batemanRay (-t) q ∈ {s : Space | etaDen s.1 s.2.1 s.2.2 t = 0} ↔
      (magneticHopfChart t (↑(batemanRay (-t) q) : OnePoint Space)).val.2 = 0
    rw [magneticHopfChart_ray, ← magnetic_pole_fiber_eq_reflected_ray_image]
    change (∃ r ∈ {s : Space | etaDen s.1 s.2.1 s.2.2 0 = 0}, batemanRay (-t) r =
      batemanRay (-t) q) ↔ _
    simp only [(batemanRay_injective (-t)).eq_iff, exists_eq_right, Set.mem_ofPred_eq]
    rcases q with ⟨x, y, z⟩
    have h := (initial_letters x y z).2
    have hn : (((initialScale (x, y, z) : ℝ) : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (by
      exact_mod_cast (initialScale_pos (x, y, z)).ne')
    rw [← star_eq_zero, h, mul_eq_zero]
    simp [hn]

/-- The Gauss chart sends the entire actual zero closure to the finite
pole circle, including the image of the spatial point at infinity. -/
theorem zeroPairGaussChart_image_zero
    (chart : OnePoint Space ≃ₜ hopfUnitSphere) (t : ℝ) (F : Set (OnePoint Space))
    (hF : ∀ s, s ∈ F ↔ zeroFiberMeridian chart s = 0) :
    zeroPairGaussChart chart t '' F =
      range (fun θ => (↑(magneticPoleCircleAt t θ) : OnePoint Space)) := by
  ext s
  obtain ⟨s, rfl⟩ := (zeroPairGaussChart chart t).surjective s
  rw [(zeroPairGaussChart chart t).injective.mem_set_image, hF, mem_magnetic_pole_iff_hopf,
    magneticHopfChart_gauss]
  rfl

/-- The Gauss chart sends the entire companion to the finite circle
whose magnetic label is the reciprocal of its original magnetic label. -/
theorem zeroPairGaussChart_image_companion
    (chart : OnePoint Space ≃ₜ hopfUnitSphere) (t u v : ℝ) (hd : 0 < u ^ 2 + v ^ 2)
    (F : Set (OnePoint Space))
    (hF : ∀ s, s ∈ F ↔
      (chart s).val.1 = star (((u : ℂ) + I * (v : ℂ))⁻¹) * (chart s).val.2) :
    zeroPairGaussChart chart t '' F =
      range (fun θ => (↑(magneticCircleAt u v t θ) : OnePoint Space)) := by
  have hn := star_eq_zero.not.mpr (complexLabel_ne_zero u v hd)
  have hR : range (fun θ => (↑(magneticCircleAt u v t θ) : OnePoint Space)) =
      compactifiedFiber (magneticFiberAt t ((u : ℂ) + I * (v : ℂ))) := by
    rw [compactifiedFiber_of_isCompact (magnetic_fiber_at_isCompact u v t hd),
      ← range_magnetic_circle_at u v t hd, ← Set.range_comp]
    rfl
  ext s
  obtain ⟨s, rfl⟩ := (zeroPairGaussChart chart t).surjective s
  rw [(zeroPairGaussChart chart t).injective.mem_set_image, hF, hR,
    mem_compactified_magnetic_fiber_iff u v t hd, magneticHopfChart_gauss]
  let w : ℂ := (u : ℂ) + I * (v : ℂ)
  let p := (chart s).val
  change p.1 = star w⁻¹ * p.2 ↔ p.2 = star w * p.1
  rw [star_inv₀, eq_inv_mul_iff_mul_eq₀ hn]
  exact eq_comm

open Qatlib.Papers.SuperfluidHel18.CenterlineCL (gaussLinking)

/-- In the Gauss chart the two positively oriented representatives are
the finite reciprocal-label magnetic circle and the magnetic pole circle. -/
private theorem gauss_chart_pair (chart : OnePoint Space ≃ₜ hopfUnitSphere)
    (t : ℝ) (w : ℂ) (hw : w ≠ 0) (F Z : Set (OnePoint Space))
    (hF : ∀ s, s ∈ F ↔ (chart s).val.1 = star w * (chart s).val.2)
    (hZ : ∀ s, s ∈ Z ↔ zeroFiberMeridian chart s = 0) :
    let r := w⁻¹
    let C := zeroPairGaussChart chart t
    (C '' F = range (fun θ => (↑(magneticCircleAt r.re r.im t θ) : OnePoint Space))) ∧
    (C '' Z = range (fun θ => (↑(magneticPoleCircleAt t θ) : OnePoint Space))) ∧
    gaussLinking (cartesianCoordinates ∘ magneticCircleAt r.re r.im t)
      (cartesianCoordinates ∘ magneticPoleCircleAt t) = 1 := by
  dsimp only
  let r := w⁻¹
  have hr : r ≠ 0 := inv_ne_zero hw
  have hd : 0 < r.re ^ 2 + r.im ^ 2 := by
    have hp : 0 < normSq r := Complex.normSq_pos.mpr hr
    simpa [Complex.normSq_apply, pow_two] using hp
  have heq : (r.re : ℂ) + I * (r.im : ℂ) = r := by
    rw [mul_comm I]
    exact Complex.re_add_im r
  refine ⟨zeroPairGaussChart_image_companion chart t r.re r.im hd F ?_,
    zeroPairGaussChart_image_zero chart t Z hZ, gaussLinking_magnetic_circle_pole_eq_one _ _ t hd⟩
  intro s
  rw [heq, show r⁻¹ = w by simp [r]]
  exact hF s

/-- The two actual magnetic fibers map to the oriented representatives
whose Euclidean Gauss integral gives their compactified linking value. -/
theorem gaussLinking_compactified_magnetic_zero_pair (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2) :
    let w : ℂ := (u : ℂ) + I * (v : ℂ)
    let r := w⁻¹
    let C := zeroPairGaussChart (magneticHopfChart t) t
    (C '' compactifiedFiber (magneticFiberAt t w) =
      range (fun θ => (↑(magneticCircleAt r.re r.im t θ) : OnePoint Space))) ∧
    (C '' compactifiedFiber (magneticFiberAt t 0) =
      range (fun θ => (↑(magneticPoleCircleAt t θ) : OnePoint Space))) ∧
    gaussLinking (cartesianCoordinates ∘ magneticCircleAt r.re r.im t)
      (cartesianCoordinates ∘ magneticPoleCircleAt t) = 1 :=
  gauss_chart_pair (magneticHopfChart t) t _ (complexLabel_ne_zero u v hd) _ _
    (mem_compactified_magnetic_fiber_iff u v t hd) (mem_compactified_magnetic_zero_iff t)

/-- The actual electric pair, after the proper quarter-turn and Gauss
chart, maps to the oriented magnetic representatives with Gauss value one. -/
theorem gaussLinking_compactified_electric_zero_pair (u v t : ℝ) (hd : 0 < u ^ 2 + v ^ 2) :
    let w : ℂ := (u : ℂ) + I * (v : ℂ)
    let r := (-I * w)⁻¹
    let C := zeroPairGaussChart (electricHopfChart t) t
    (C '' compactifiedFiber (electricFiberAt t w) =
      range (fun θ => (↑(magneticCircleAt r.re r.im t θ) : OnePoint Space))) ∧
    (C '' compactifiedFiber (electricFiberAt t 0) =
      range (fun θ => (↑(magneticPoleCircleAt t θ) : OnePoint Space))) ∧
    gaussLinking (cartesianCoordinates ∘ magneticCircleAt r.re r.im t)
      (cartesianCoordinates ∘ magneticPoleCircleAt t) = 1 := by
  dsimp only
  apply gauss_chart_pair (electricHopfChart t) t _
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (complexLabel_ne_zero u v hd)) _ _
    _ (mem_compactified_electric_zero_iff t)
  intro s
  have hd' : 0 < v ^ 2 + (-u) ^ 2 := by simpa [add_comm] using hd
  rw [mem_compactified_electric_fiber_iff, rotated_electric_label]
  exact mem_compactified_magnetic_fiber_iff v (-u) t hd' _

end Qatlib.Papers.KnottedLight08.NullLinking
