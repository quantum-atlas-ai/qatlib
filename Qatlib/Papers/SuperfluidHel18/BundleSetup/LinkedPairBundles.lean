/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KnottedLight08.NullLinking.MagneticLinkingValue
public import Qatlib.Papers.SuperfluidHel18.CenterlineCL.NonuniformCL
public import Qatlib.Papers.SuperfluidHel18.SeifertCWF.RibbonCWF
public import Qatlib.Papers.SuperfluidHel18.BundleSetup.LinkTwistSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-filament bundles realising the twist–writhe decomposition

[Kedia2018SuperfluidHelicity], Sections IV and VI, Eqs. (5) and (9),
[DOI](https://doi.org/10.1103/PhysRevFluids.3.104702).
The finite-sum algebra of `Qatlib.Papers.SuperfluidHel18.BundleSetup.LinkTwistSplit`
takes linking, twist and writhe as real data. This module exhibits two-filament bundles
whose linking and writhe are actual Gauss integrals and for which the thin-tube
decomposition holds for a geometric reason.

* The Hopf pair of planar circles of [IrvineBouwmeester2008KnottedLight]: the Gauss
  linking integral of both ordered pairs is one and both self integrals vanish, by
  the public library. The decomposition holds with the frame writhe equal to each
  filament's own (vanishing) writhe, both ordered twists equal one, and the rescaled
  helicity of equation (9) is `1/2`, carried entirely by the twist term.
* The core–offset pair of a normal ribbon: the Călugăreanu–White–Fuller identity of
  the public library makes the Gauss linking of both ordered pairs equal the core
  writhe plus the ribbon twist. The decomposition holds with a common frame writhe,
  the core writhe, and the exact remainder is the squared-circulation weighted
  deviation of the offset's writhe from the core's. For the rotating ribbon over the
  unit circle the core writhe is zero and the twist is minus the integer twist rate.

The offsets of a ribbon pair are not shown to have the same writhe as the core, so the
paper's identification of the frame writhe with each filament's own writhe is exact
for the Hopf pair and holds for a ribbon pair only up to that deviation.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfluidHel18.BundleSetup

open Qatlib.Papers.KnottedLight08.NullLinking
open Qatlib.Papers.KnotLight13.TorusFamily (batemanRay_zero)
open Qatlib.Papers.KnottedLight08.HopfField (dot3)
open Qatlib.Papers.SuperfluidHel18.CenterlineCL
open Qatlib.Papers.SuperfluidHel18.SeifertCWF
open Qatlib.Papers.SuperfluidHel18.VanishCharge (linkingPart)
open Set
open scoped BigOperators Real

/-! ### The Hopf pair of planar circles -/

/-- The two-filament Hopf bundle on the initial slice of the Hopf construction:
filament `0` is the magnetic circle of positive real label `u`, filament `1` the
pole circle. -/
def hopfPairFilaments (u : ℝ) : Fin 2 → ℝ → (Fin 3 → ℝ)
  | 0, θ => realLabelMagneticCircle u θ
  | 1, θ => cartesianCoordinates (magneticPoleCircleAt 0 θ)

/-- The first filament of the Hopf bundle is the real-label circle. -/
theorem hopfPairFilaments_zero (u : ℝ) : hopfPairFilaments u 0 = realLabelMagneticCircle u := rfl

/-- The second filament of the Hopf bundle is the pole circle on the initial slice,
that is, the unit circle of the plane `x = 0` traversed with the orientation of the
magnetic field. -/
theorem hopfPairFilaments_one_eq (u θ : ℝ) :
    hopfPairFilaments u 1 θ = ![0, Real.cos θ, -Real.sin θ] := by
  simp [hopfPairFilaments, magneticPoleCircleAt, batemanRay_zero, cartesianCoordinates]

/-- The real-label circle is `C¹`. -/
theorem contDiff_realLabelMagneticCircle (u : ℝ) (hu : 0 < u) :
    ContDiff ℝ 1 (realLabelMagneticCircle u) := by
  apply contDiff_pi'
  intro j
  fin_cases j
  · show ContDiff ℝ 1 fun θ => -Real.sin θ / u
    exact (Real.contDiff_sin.neg).div contDiff_const fun _ => hu.ne'
  · show ContDiff ℝ 1 fun θ => (Real.sqrt (u ^ 2 + 1) * Real.cos θ - 1) / u
    exact (((contDiff_const).mul Real.contDiff_cos).sub contDiff_const).div contDiff_const
      fun _ => hu.ne'
  · show ContDiff ℝ 1 fun θ => -Real.sin θ
    exact Real.contDiff_sin.neg

/-- The pole circle on the initial slice is `C¹`. -/
theorem contDiff_poleCircle :
    ContDiff ℝ 1 (fun θ => cartesianCoordinates (magneticPoleCircleAt 0 θ)) := by
  have h : (fun θ => cartesianCoordinates (magneticPoleCircleAt 0 θ))
      = fun θ => (![0, Real.cos θ, -Real.sin θ] : Fin 3 → ℝ) :=
    funext (hopfPairFilaments_one_eq 0)
  rw [h]
  apply contDiff_pi'
  intro j
  fin_cases j
  · exact contDiff_const
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.neg

/-- Both filaments of the Hopf bundle are `C¹`. -/
theorem contDiff_hopfPairFilaments (u : ℝ) (hu : 0 < u) (i : Fin 2) :
    ContDiff ℝ 1 (hopfPairFilaments u i) := by
  fin_cases i
  · exact contDiff_realLabelMagneticCircle u hu
  · exact contDiff_poleCircle

/-- The filaments of the Hopf bundle share no point. -/
theorem hopfPairFilaments_disjoint (u : ℝ) (hu : 0 < u) :
    ∀ s t, hopfPairFilaments u 0 s ≠ hopfPairFilaments u 1 t := by
  intro s t h
  have h' : cartesianCoordinates (magneticCircleAt u 0 0 s)
      = cartesianCoordinates (magneticPoleCircleAt 0 t) := by
    rw [← realLabelMagneticCircle_eq u s hu]
    exact h
  exact (Set.disjoint_left.mp (magnetic_circle_disjoint_pole u 0 0 (by positivity)))
    (Set.mem_range_self s) (cartesianCoordinates.injective h' ▸ Set.mem_range_self t)

/-- The Gauss linking integral of the real-label circle with the pole circle is one. -/
theorem gaussLinking_hopfPairFilaments_zero_one (u : ℝ) (hu : 0 < u) :
    gaussLinking (hopfPairFilaments u 0) (hopfPairFilaments u 1) = 1 :=
  gaussLinking_real_label_pole_eq_one u hu

/-- The Gauss linking integral of the pole circle with the real-label circle is one. -/
theorem gaussLinking_hopfPairFilaments_one_zero (u : ℝ) (hu : 0 < u) :
    gaussLinking (hopfPairFilaments u 1) (hopfPairFilaments u 0) = 1 := by
  rw [gaussLinking_symm (hopfPairFilaments u 1) (hopfPairFilaments u 0)
    (contDiff_hopfPairFilaments u hu 1) (contDiff_hopfPairFilaments u hu 0)
    (fun s t => (hopfPairFilaments_disjoint u hu t s).symm)]
  exact gaussLinking_hopfPairFilaments_zero_one u hu

/-- The real-label circle lies in the plane through the origin with normal `![u, 0, -1]`. -/
theorem dot3_hopfPairFilaments_zero (u : ℝ) (hu : u ≠ 0) (θ : ℝ) :
    dot3 ![u, 0, -1] (hopfPairFilaments u 0 θ) = 0 := by
  rw [hopfPairFilaments_zero]
  show u * (-Real.sin θ / u) + 0 * ((Real.sqrt (u ^ 2 + 1) * Real.cos θ - 1) / u)
    + (-1) * (-Real.sin θ) = 0
  have h : u * (-Real.sin θ / u) = -Real.sin θ := by field_simp
  rw [h]
  ring

/-- The pole circle on the initial slice lies in the plane `x = 0`. -/
theorem dot3_hopfPairFilaments_one (u θ : ℝ) :
    dot3 ![1, 0, 0] (hopfPairFilaments u 1 θ) = 0 := by
  rw [hopfPairFilaments_one_eq]
  simp [dot3]

/-- Both filaments of the Hopf bundle are planar, so their Gauss self integrals vanish. -/
theorem gaussWrithe_hopfPairFilaments_eq_zero (u : ℝ) (hu : 0 < u) (i : Fin 2) :
    gaussWrithe (hopfPairFilaments u i) = 0 := by
  have hn0 : (![u, 0, -1] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 2
    norm_num at this
  have hn1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  fin_cases i
  · exact gaussLinking_coplanar_eq_zero _ _ _ hn0 0 (dot3_hopfPairFilaments_zero u hu.ne')
      (dot3_hopfPairFilaments_zero u hu.ne') (contDiff_hopfPairFilaments u hu 0)
      (contDiff_hopfPairFilaments u hu 0)
  · exact gaussLinking_coplanar_eq_zero _ _ _ hn1 0 (dot3_hopfPairFilaments_one u)
      (dot3_hopfPairFilaments_one u) (contDiff_hopfPairFilaments u hu 1)
      (contDiff_hopfPairFilaments u hu 1)

/-- Every ordered pair of distinct filaments of the Hopf bundle has Gauss linking one,
and every filament has vanishing Gauss writhe. -/
theorem gaussLinking_hopfPairFilaments (u : ℝ) (hu : 0 < u) (i j : Fin 2) :
    gaussLinking (hopfPairFilaments u i) (hopfPairFilaments u j)
      = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j
  · exact gaussWrithe_hopfPairFilaments_eq_zero u hu 0
  · exact gaussLinking_hopfPairFilaments_zero_one u hu
  · exact gaussLinking_hopfPairFilaments_one_zero u hu
  · exact gaussWrithe_hopfPairFilaments_eq_zero u hu 1

/-- The centerline helicity of the Hopf bundle with self writhes taken as actual Gauss
self integrals: both writhes vanish and both ordered linkings equal one. -/
theorem centerlineHelicityGaussSelf_hopfPair (u : ℝ) (hu : 0 < u) (κ : Fin 2 → ℝ) :
    centerlineHelicityGaussSelf κ (hopfPairFilaments u) = 2 * κ 0 * κ 1 := by
  rw [centerlineHelicityGaussSelf_eq, pairLinkingGauss_eq]
  have hw : writheGaussPart κ (hopfPairFilaments u) = 0 := by
    simp only [writheGaussPart, gaussWrithe_hopfPairFilaments_eq_zero u hu, mul_zero,
      Finset.sum_const_zero]
  rw [hw, add_zero]
  simp only [Fin.sum_univ_two, gaussLinking_hopfPairFilaments_zero_one u hu,
    gaussLinking_hopfPairFilaments_one_zero u hu]
  norm_num
  ring

/-- The Hopf bundle satisfies the thin-tube decomposition with the frame writhe equal to
each filament's own writhe and twist defined as linking minus writhe. -/
theorem linkTwistSplit_hopfPair (u : ℝ) :
    LinkTwistSplit (fun i j => gaussLinking (hopfPairFilaments u i) (hopfPairFilaments u j))
      (fun i j => gaussLinking (hopfPairFilaments u i) (hopfPairFilaments u j)
        - gaussWrithe (hopfPairFilaments u i))
      (fun i _ => gaussWrithe (hopfPairFilaments u i)) := fun _ _ _ => by ring

/-- The off-diagonal twist sum of the Hopf bundle is two: each ordered twist is the
linking integral one. -/
theorem offDiagonalPairSum_hopfPair_twist (u : ℝ) (hu : 0 < u) :
    offDiagonalPairSum (fun i j => gaussLinking (hopfPairFilaments u i)
        (hopfPairFilaments u j) - gaussWrithe (hopfPairFilaments u i)) = 2 := by
  have h : ∀ i j : Fin 2, gaussLinking (hopfPairFilaments u i) (hopfPairFilaments u j)
      - gaussWrithe (hopfPairFilaments u i) = if i = j then 0 else 1 := by
    intro i j
    rw [gaussLinking_hopfPairFilaments u hu, gaussWrithe_hopfPairFilaments_eq_zero u hu,
      sub_zero]
  simp only [offDiagonalPairSum, h, Fin.sum_univ_two]
  norm_num

/-- The average writhe of the Hopf bundle vanishes. -/
theorem averageWrithe_hopfPair (u : ℝ) (hu : 0 < u) :
    averageWrithe (fun i => gaussWrithe (hopfPairFilaments u i)) = 0 := by
  rw [averageWrithe]
  simp [gaussWrithe_hopfPairFilaments_eq_zero u hu]

/-- Equation (9) on the Hopf bundle: for equal circulations the rescaled centerline
helicity is carried entirely by the twist term and equals `1/2`. -/
theorem div_sq_totalCirculation_hopfPair (u : ℝ) (hu : 0 < u) (κ₀ : ℝ) (hκ : κ₀ ≠ 0) :
    centerlineHelicityGaussSelf (fun _ : Fin 2 => κ₀) (hopfPairFilaments u)
        / ((2 : ℝ) * κ₀) ^ 2 = 1 / 2 := by
  rw [centerlineHelicityGaussSelf_hopfPair u hu, mul_pow]
  field_simp

/-! ### The core–offset pair of a normal ribbon -/

/-- The two-filament ribbon bundle of a framed centerline at width `a`: filament `0` is
the core, filament `1` its normal offset. -/
def ribbonPairFilaments (γ N : ℝ → (Fin 3 → ℝ)) (a : ℝ) : Fin 2 → ℝ → (Fin 3 → ℝ)
  | 0, s => γ s
  | 1, s => normalRibbonPoint γ N a s

/-- The hypotheses of the Călugăreanu–White–Fuller identity for a normal ribbon: a
simple closed `C³` unit-speed centerline on `[0, 2π]` with a `2π`-periodic `C²` unit
normal field orthogonal to it. -/
structure NormalRibbon (γ N : ℝ → (Fin 3 → ℝ)) : Prop where
  /-- The centerline is `C³`. -/
  contDiff_core : ContDiff ℝ 3 γ
  /-- The normal field is `C²`. -/
  contDiff_normal : ContDiff ℝ 2 N
  /-- The centerline closes after `2π`. -/
  periodic_core : Function.Periodic γ (2 * π)
  /-- The normal field closes after `2π`. -/
  periodic_normal : Function.Periodic N (2 * π)
  /-- The centerline is simple on one period. -/
  injective_core : InjOn γ (Ico 0 (2 * π))
  /-- The centerline is parametrized at unit speed. -/
  unit_speed : ∀ s, dot3 (deriv γ s) (deriv γ s) = 1
  /-- The normal field has unit length. -/
  unit_normal : ∀ s, dot3 (N s) (N s) = 1
  /-- The normal field is orthogonal to the centerline. -/
  orth_normal : ∀ s, dot3 (deriv γ s) (N s) = 0

/-- Every offset of a normal ribbon is `C¹`. -/
theorem NormalRibbon.contDiff_offset {γ N : ℝ → (Fin 3 → ℝ)} (h : NormalRibbon γ N) (a : ℝ) :
    ContDiff ℝ 1 (normalRibbonPoint γ N a) :=
  (h.contDiff_core.of_le (by norm_num)).add
    ((h.contDiff_normal.of_le (by norm_num)).const_smul a)

/-- Călugăreanu–White–Fuller for the ribbon: every sufficiently narrow positive offset
is disjoint from the core, and its Gauss linking with the core is the core writhe plus
the ribbon twist. -/
theorem NormalRibbon.exists_gaussLinking_offset {γ N : ℝ → (Fin 3 → ℝ)} (h : NormalRibbon γ N) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      (∀ s t, γ s ≠ normalRibbonPoint γ N a t) ∧
      gaussLinking γ (normalRibbonPoint γ N a) = gaussWrithe γ + ribbonTwist γ N :=
  exists_normalRibbon_gaussLinking_eq_writhe_add_twist h.contDiff_core h.contDiff_normal
    h.periodic_core h.periodic_normal h.injective_core h.unit_speed h.unit_normal h.orth_normal

/-- For every sufficiently narrow positive offset, both ordered pairs of the ribbon
bundle have the same Gauss linking: the core writhe plus the ribbon twist. -/
theorem NormalRibbon.gaussLinking_ribbonPair {γ N : ℝ → (Fin 3 → ℝ)} (h : NormalRibbon γ N) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      ∀ i j : Fin 2, i ≠ j →
        gaussLinking (ribbonPairFilaments γ N a i) (ribbonPairFilaments γ N a j)
          = gaussWrithe γ + ribbonTwist γ N := by
  obtain ⟨ε, hε, hcwf⟩ := h.exists_gaussLinking_offset
  refine ⟨ε, hε, fun a ha haε i j hij => ?_⟩
  have hsymm : gaussLinking (normalRibbonPoint γ N a) γ
      = gaussLinking γ (normalRibbonPoint γ N a) :=
    gaussLinking_symm _ _ (h.contDiff_offset a) (h.contDiff_core.of_le (by norm_num))
      (fun s t => ((hcwf a ha haε).1 t s).symm)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (hcwf a ha haε).2
  · exact hsymm.trans (hcwf a ha haε).2
  · exact absurd rfl hij

/-- The ribbon bundle satisfies the thin-tube decomposition with the common frame
writhe given by the core writhe and with twist equal to the ribbon twist in both
directions. -/
theorem NormalRibbon.linkTwistSplit_ribbonPair {γ N : ℝ → (Fin 3 → ℝ)} (h : NormalRibbon γ N) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      LinkTwistSplit
        (fun i j => gaussLinking (ribbonPairFilaments γ N a i) (ribbonPairFilaments γ N a j))
        (fun _ _ => ribbonTwist γ N) (fun _ _ => gaussWrithe γ) := by
  obtain ⟨ε, hε, hl⟩ := h.gaussLinking_ribbonPair
  refine ⟨ε, hε, fun a ha haε i j hij => ?_⟩
  show gaussLinking (ribbonPairFilaments γ N a i) (ribbonPairFilaments γ N a j)
    = ribbonTwist γ N + gaussWrithe γ
  rw [hl a ha haε i j hij]
  ring

/-- The weighted linking part of a two-filament bundle with constant pairwise data is
twice the circulation product times the data. -/
theorem linkingPart_const_pair (κ : Fin 2 → ℝ) (c : ℝ) :
    linkingPart κ (fun _ _ => c) = 2 * κ 0 * κ 1 * c := by
  simp only [linkingPart, Fin.sum_univ_two]
  norm_num
  ring

/-- The centerline helicity of the ribbon bundle: the twist term `2 κ₀ κ₁ Tw`, the core
writhe times the squared total circulation, and the offset's squared circulation times
its writhe deviation from the core. -/
theorem NormalRibbon.centerlineHelicityGaussSelf_ribbonPair {γ N : ℝ → (Fin 3 → ℝ)}
    (h : NormalRibbon γ N) (κ : Fin 2 → ℝ) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      centerlineHelicityGaussSelf κ (ribbonPairFilaments γ N a)
        = 2 * κ 0 * κ 1 * ribbonTwist γ N + gaussWrithe γ * (κ 0 + κ 1) ^ 2
          + κ 1 ^ 2 * (gaussWrithe (normalRibbonPoint γ N a) - gaussWrithe γ) := by
  obtain ⟨ε, hε, hsplit⟩ := h.linkTwistSplit_ribbonPair
  refine ⟨ε, hε, fun a ha haε => ?_⟩
  have hmain : centerlineHelicityGaussSelf κ (ribbonPairFilaments γ N a)
      = linkingPart κ (fun _ _ => ribbonTwist γ N)
        + gaussWrithe γ * (∑ j, κ j) ^ 2
        + ∑ i, κ i ^ 2 * (gaussWrithe (ribbonPairFilaments γ N a i) - gaussWrithe γ) :=
    centerlineHelicity_eq_of_frameWrithe_const κ _ _ _ _ _ (hsplit a ha haε) (fun _ _ _ => rfl)
  have hcore : ribbonPairFilaments γ N a 0 = γ := rfl
  have hoffset : ribbonPairFilaments γ N a 1 = normalRibbonPoint γ N a := rfl
  have hdev : ∑ i, κ i ^ 2 * (gaussWrithe (ribbonPairFilaments γ N a i) - gaussWrithe γ)
      = κ 1 ^ 2 * (gaussWrithe (normalRibbonPoint γ N a) - gaussWrithe γ) := by
    rw [Fin.sum_univ_two, hcore, hoffset]
    simp
  rw [hmain, linkingPart_const_pair, Fin.sum_univ_two, hdev]

/-! ### The rotating ribbon over the unit circle -/

/-- The unit circle is `C³`. -/
theorem contDiff_circleCurve : ContDiff ℝ 3 circleCurve := by
  apply contDiff_pi'
  intro j
  fin_cases j
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

/-- The rotating normal over the unit circle is `C²` for every real twist rate. -/
theorem contDiff_circleRibbonNormal (m : ℝ) : ContDiff ℝ 2 (circleRibbonNormal m) := by
  apply contDiff_pi'
  intro j
  fin_cases j
  · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul Real.contDiff_cos
  · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul Real.contDiff_sin
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The unit circle closes after `2π`. -/
theorem periodic_circleCurve : Function.Periodic circleCurve (2 * π) := by
  intro s
  simp [circleCurve]

/-- The rotating normal closes after `2π` exactly for integer twist rates. -/
theorem periodic_circleRibbonNormal (m : ℤ) :
    Function.Periodic (circleRibbonNormal (m : ℝ)) (2 * π) := by
  intro s
  have hm : ((m : ℝ) * (s + 2 * π)) = (m : ℝ) * s + (m : ℤ) * (2 * π) := by
    ring
  simp only [circleRibbonNormal, hm, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- An integer multiple of the full turn that is shorter than a full turn in absolute
value is zero. -/
private theorem int_eq_zero_of_two_mul_pi {k : ℤ} {s t : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (ht : t ∈ Ico 0 (2 * π)) (h : t = 2 * (k : ℝ) * π + s) : k = 0 := by
  have hst : |t - s| < 2 * π := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  rw [h, add_sub_cancel_right, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two] at hst
  have hk' : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by linarith
  have hk : -1 < (k : ℝ) ∧ (k : ℝ) < 1 :=
    abs_lt.mp (lt_of_mul_lt_mul_right hk' Real.two_pi_pos.le)
  have h1 : k - 1 < 0 := by
    apply (Int.cast_lt_zero (R := ℝ)).mp
    show ((k - 1 : ℤ) : ℝ) < 0
    push_cast
    linarith [hk.2]
  have h2 : -1 - k < 0 := by
    apply (Int.cast_lt_zero (R := ℝ)).mp
    show ((-1 - k : ℤ) : ℝ) < 0
    push_cast
    linarith [hk.1]
  omega

/-- The unit circle is simple on one period. -/
theorem injOn_circleCurve : InjOn circleCurve (Ico 0 (2 * π)) := by
  intro s hs t ht h
  have hcos : Real.cos s = Real.cos t := by
    have := congrFun h 0
    simpa [circleCurve] using this
  have hsin : Real.sin s = Real.sin t := by
    have := congrFun h 1
    simpa [circleCurve] using this
  rcases Real.cos_eq_cos_iff.mp hcos with ⟨k, hk | hk⟩
  · have hk' : t = 2 * (k : ℝ) * π + s := hk
    have hk0 := int_eq_zero_of_two_mul_pi hs ht hk'
    subst hk0
    subst hk'
    simp
  · rcases Real.sin_eq_sin_iff.mp hsin with ⟨l, hl | hl⟩
    · have hl' : t = 2 * (l : ℝ) * π + s := hl
      have hl0 := int_eq_zero_of_two_mul_pi hs ht hl'
      subst hl0
      subst hl'
      simp
    · exfalso
      have hEq : (2 : ℝ) * (k : ℝ) * π = (2 * (l : ℝ) + 1) * π := by linarith [hk, hl]
      have hEq' : ((2 * k : ℤ) : ℝ) = ((2 * l + 1 : ℤ) : ℝ) := by
        have := mul_right_cancel₀ Real.pi_ne_zero hEq
        push_cast
        linarith
      have := Int.cast_inj.mp hEq'
      omega

/-- The unit circle is parametrized at unit speed. -/
theorem unit_speed_circleCurve (s : ℝ) :
    dot3 (deriv circleCurve s) (deriv circleCurve s) = 1 := by
  rw [deriv_circleCurve]
  show (-Real.sin s) * (-Real.sin s) + Real.cos s * Real.cos s + (0 : ℝ) * 0 = 1
  linear_combination Real.sin_sq_add_cos_sq s

/-- The unit circle lies in the plane `z = 0`. -/
theorem dot3_circleCurve (s : ℝ) : dot3 ![0, 0, 1] (circleCurve s) = 0 := by
  simp [circleCurve, dot3]

/-- The Gauss self integral of the planar unit circle vanishes. -/
theorem gaussWrithe_circleCurve_eq_zero : gaussWrithe circleCurve = 0 := by
  have hn : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 2
    norm_num at this
  exact gaussLinking_coplanar_eq_zero _ _ _ hn 0 (dot3_circleCurve) (dot3_circleCurve)
    (contDiff_circleCurve.of_le (by norm_num)) (contDiff_circleCurve.of_le (by norm_num))

/-- The rotating normal over the unit circle is a normal ribbon for every integer
twist rate. -/
theorem circleRibbon (m : ℤ) : NormalRibbon circleCurve (circleRibbonNormal (m : ℝ)) where
  contDiff_core := contDiff_circleCurve
  contDiff_normal := contDiff_circleRibbonNormal _
  periodic_core := periodic_circleCurve
  periodic_normal := periodic_circleRibbonNormal m
  injective_core := injOn_circleCurve
  unit_speed := unit_speed_circleCurve
  unit_normal := circleRibbonNormal_self_eq_one _
  orth_normal := circleRibbonNormal_orth_tangent _

/-- For the rotating ribbon over the unit circle, a sufficiently narrow offset along the
normal is disjoint from the circle and has Gauss linking `-m` with it: the core writhe
is zero and the ribbon twist is minus the integer twist rate. -/
theorem circleRibbon_gaussLinking_offset (m : ℤ) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      (∀ s t, circleCurve s ≠ normalRibbonPoint circleCurve (circleRibbonNormal (m : ℝ)) a t)
      ∧ gaussLinking circleCurve (normalRibbonPoint circleCurve (circleRibbonNormal (m : ℝ)) a)
          = -(m : ℝ) := by
  obtain ⟨ε, hε, h⟩ := (circleRibbon m).exists_gaussLinking_offset
  refine ⟨ε, hε, fun a ha haε => ⟨(h a ha haε).1, ?_⟩⟩
  rw [(h a ha haε).2, gaussWrithe_circleCurve_eq_zero, ribbonTwist_circle_eq, zero_add]

/-- The centerline helicity of the rotating circle ribbon bundle: the twist term
`-2m κ₀ κ₁` and the offset's squared circulation times its own Gauss writhe. -/
theorem centerlineHelicityGaussSelf_circleRibbonPair (m : ℤ) (κ : Fin 2 → ℝ) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      centerlineHelicityGaussSelf κ
          (ribbonPairFilaments circleCurve (circleRibbonNormal (m : ℝ)) a)
        = -(2 * (m : ℝ)) * κ 0 * κ 1
          + κ 1 ^ 2 * gaussWrithe (normalRibbonPoint circleCurve (circleRibbonNormal (m : ℝ)) a) := by
  obtain ⟨ε, hε, h⟩ := (circleRibbon m).centerlineHelicityGaussSelf_ribbonPair κ
  refine ⟨ε, hε, fun a ha haε => ?_⟩
  rw [h a ha haε, gaussWrithe_circleCurve_eq_zero, ribbonTwist_circle_eq]
  ring

/-- Equation (9) on the rotating circle ribbon bundle with equal circulations: the
rescaled centerline helicity is `-m/2`, the twist term, plus a quarter of the offset's
writhe. -/
theorem div_sq_totalCirculation_circleRibbonPair (m : ℤ) (κ₀ : ℝ) (hκ : κ₀ ≠ 0) :
    ∃ ε > 0, ∀ a : ℝ, 0 < a → a < ε →
      centerlineHelicityGaussSelf (fun _ : Fin 2 => κ₀)
          (ribbonPairFilaments circleCurve (circleRibbonNormal (m : ℝ)) a)
          / ((2 : ℝ) * κ₀) ^ 2
        = -(m : ℝ) / 2
          + gaussWrithe (normalRibbonPoint circleCurve (circleRibbonNormal (m : ℝ)) a) / 4 := by
  obtain ⟨ε, hε, h⟩ := centerlineHelicityGaussSelf_circleRibbonPair m (fun _ : Fin 2 => κ₀)
  refine ⟨ε, hε, fun a ha haε => ?_⟩
  rw [h a ha haε, mul_pow]
  field_simp
  ring

end Qatlib.Papers.SuperfluidHel18.BundleSetup
