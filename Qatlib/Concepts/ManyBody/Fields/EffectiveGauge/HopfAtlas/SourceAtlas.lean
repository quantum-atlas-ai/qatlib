/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.CoulombOrbit
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.SupportGeometry
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.SmoothSeedAtlas
public import Qatlib.Concepts.ManyBody.Fields.EffectiveGauge.HopfAtlas.HopfSectionObstruction

@[expose] public section

/-!
# A chartwise Coulomb atlas from periodic source data

A positive support gap gives a smooth periodic reference on the physical cube. A certified
mean cell fixes the winding, and either admissible origin chart fixes the remaining phase.
The charts agree up to a spatially constant left circle phase on their overlap. The obstruction
already applies to families over constant spins with continuous evaluation at the origin.
The analytic construction uses exact source and Poisson data.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion ContDiff

namespace Qatlib.Concepts.EffectiveGauge.HopfAtlas

open Qatlib.Concepts.EffectiveGauge.HopfAtlas
open Qatlib.Concepts.EffectiveGauge.RationalFlow

/-- Every spin admits a chart that remains valid on the entire closed quaternion ball
of radius one quarter around it. -/
theorem exists_robust_seed_chart (s : ℍ) :
    ∃ a : SeedChart, ∀ t : ℍ, ‖t - s‖ ≤ 1 / 4 → SeedChartValid a t := by
  have hcoord (t : ℍ) : |t.imI - s.imI| ≤ ‖t - s‖ :=
    quaternionCoordinateCLM_norm_le 1 (t - s)
  by_cases hs : 0 ≤ s.imI
  · refine ⟨.north, fun t ht => ?_⟩
    change -(1 / 2 : ℝ) < t.imI
    linarith [(abs_le.mp ((hcoord t).trans ht)).1]
  · refine ⟨.south, fun t ht => ?_⟩
    change t.imI < (1 / 2 : ℝ)
    linarith [(abs_le.mp ((hcoord t).trans ht)).2]

/-- In each admissible chart, the original smooth periodic unit source and a strictly interior
support set determine a smooth periodic unit reference with the corresponding origin seed. -/
theorem exists_periodic_reference_in_seed_chart (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖ = 1) (hp : IsPeriodicField v)
    (B : Set SpatialPoint) (hB : ∀ x ∈ B, InFundamentalCube x)
    (μ : ℝ) (hμ : 0 < μ) (hgap : ∀ x ∈ B, ∀ z, OnCubeBoundary z → μ ≤ ‖x - z‖)
    (hoff : ∀ x y, InFundamentalCube x → InFundamentalCube y → x ∉ B → y ∉ B → v x = v y)
    (a : SeedChart) (ha : SeedChartValid a (sourceQuaternion v 0)) :
    ∃ q : QuaternionField, IsPeriodicField q ∧ IsSmoothUnitLift (sourceQuaternion v) q ∧
      q 0 = exactChartSeed a (sourceQuaternion v 0) ∧
      HasConstantCollar q (gluingWidth (μ / 2)) (exactChartSeed a (sourceQuaternion v 0)) := by
  let s := sourceQuaternion v 0
  let seed := exactChartSeed a s
  have hseed := exactChartSeed_spec a s rfl ((spinOfVector_norm _).trans (hu 0)) ha
  have hc := support_background_collar v B hB μ hμ hgap hoff
  have hs := spin_field_periodic hp
  have he := half_pos hμ
  obtain ⟨hper, hlift⟩ := periodicReference_spec v hv hu seed hseed.1 hs _ he s hc hseed.2.1
  exact ⟨_, hper, hlift,
    periodicReference_origin v hv hu seed hseed.1 hs _ he s hc hseed.2.1,
    periodicReference_collar v hv hu seed hseed.1 hs _ he s hc hseed.2.1⟩

/-- The three physical connection means lie strictly inside the specified width-three-quarter
cells, with endpoints offset by one eighth and seven eighths from the cell shifts. -/
def InCoulombMeanCell (shift : Fin 3 → ℝ) (q : QuaternionField) : Prop :=
  ∀ j, shift j + 1 / 8 < physicalCubeMean (fun x => connection q x j) ∧
    physicalCubeMean (fun x => connection q x j) < shift j + 7 / 8

/-- A Coulomb atlas assigns the unique chart-normalized lift in the given cells to each
admissible chart, with the constant left transition and unchanged connection on overlaps. -/
def IsCoulombAtlas (v : SpatialPoint → SpatialPoint) (shift : Fin 3 → ℝ)
    (Q : SeedChart → QuaternionField) : Prop :=
  let s := sourceQuaternion v 0
  (∀ a, SeedChartValid a s →
    IsPeriodicCoulombLift v (Q a) ∧ InCoulombMeanCell shift (Q a) ∧
    Q a 0 = exactChartSeed a s ∧
    ∀ r, IsPeriodicCoulombLift v r → InCoulombMeanCell shift r →
      HasSeedChartPhase a (r 0) → r = Q a) ∧
  ∀ a b, SeedChartValid a s → SeedChartValid b s →
    Q b = constantLeftGauge (seedChartTransition a b s) (Q a) ∧
    ∀ x j, connection (Q b) x j = connection (Q a) x j

/-- A single certified mean sector for a smooth periodic reference yields a unique Coulomb
representative in each admissible origin chart. Both charts use the same cells. On an overlap
their representatives are related by the seed transition, with identical physical connections. -/
theorem coulomb_atlas_of_reference (v : SpatialPoint → SpatialPoint) (hv : ContDiff ℝ ∞ v)
    (q : QuaternionField) (hq : IsSmoothUnitLift (sourceQuaternion v) q) (hp : IsPeriodicField q)
    (result : SourceMeanSectorResult)
    (hc : SourceMeanSectorCertificate (fun j => physicalCubeMean (fun x => connection q x j)) result) :
    ∃ Q, IsCoulombAtlas v (fun j => (result.choices j).shift) Q := by
  let s := sourceQuaternion v 0
  let Q₀ := selectedPoissonGauge q hq.1 hp result
  have hu : ∀ x, ‖q x‖ = 1 := fun x => (hq.2 x).1
  have h₀ : IsPeriodicCoulombLift v Q₀ :=
    ⟨⟨selectedPoissonGauge_contDiff q hq.1 hp result, fun x =>
      ⟨selectedPoissonGauge_norm q hq.1 hp hu result x,
        (selectedPoissonGauge_hopf q hq.1 hp result x).trans (hq.2 x).2⟩⟩,
      selectedPoissonGauge_periodic q hq.1 hp result,
      selectedPoissonGauge_solenoidal q hq.1 hp hu result⟩
  let c := fun a => exactChartSeed a s * star (Q₀ 0)
  let Q := fun a => constantLeftGauge (c a) Q₀
  have hs : s.re = 0 := rfl
  have hsn : ‖s‖ = 1 := by
    change ‖sourceQuaternion v 0‖ = 1
    rw [← (h₀.1.2 0).2, hopf_norm, (h₀.1.2 0).1, one_pow]
  have hspec (a : SeedChart) (ha : SeedChartValid a s) :=
    exactChartSeed_spec a s hs hsn ha
  have hunit (a : SeedChart) (ha : SeedChartValid a s) : ‖c a‖ = 1 :=
    sameHopf_ratio_norm _ _ (h₀.1.2 0).1 (hspec a ha).1
  have hi (a : SeedChart) (ha : SeedChartValid a s) : (c a).imJ = 0 ∧ (c a).imK = 0 :=
    sameHopf_ratio_components _ _ (h₀.1.2 0).1 (hspec a ha).1
      ((hspec a ha).2.1.trans (h₀.1.2 0).2.symm)
  have horigin (a : SeedChart) : Q a 0 = exactChartSeed a s :=
    sameHopf_ratio_action _ _ (h₀.1.2 0).1
  have hconn (a : SeedChart) (ha : SeedChartValid a s) (x : SpatialPoint) (j : Fin 3) :
      connection (Q a) x j = connection Q₀ x j :=
    constantLeftGauge_connection _ (hunit a ha) (hi a ha) _ h₀.1.1 x j
  have hQ (a : SeedChart) (ha : SeedChartValid a s) : IsPeriodicCoulombLift v (Q a) :=
    ⟨⟨constantLeftGauge_contDiff _ _ h₀.1.1, fun x =>
      ⟨constantLeftGauge_norm _ (hunit a ha) _ (fun y => (h₀.1.2 y).1) x,
        (constantLeftGauge_hopf _ (hunit a ha) (hi a ha) _ x).trans (h₀.1.2 x).2⟩⟩,
      constantLeftGauge_periodic _ _ h₀.2.1,
      constantLeftGauge_solenoidal _ (hunit a ha) (hi a ha) _ h₀.1.1 h₀.2.2⟩
  refine ⟨Q, ?_, ?_⟩
  · intro a ha
    have hm : InCoulombMeanCell (fun j => (result.choices j).shift) (Q a) := by
      intro j
      rw [show (fun x => connection (Q a) x j) = (fun x => connection Q₀ x j) from
        funext (fun x => hconn a ha x j)]
      exact selectedPoissonGauge_mean_cell q hq.1 hp hu result hc j
    refine ⟨hQ a ha, hm, horigin a, ?_⟩
    intro r hr hmr hphase
    have hzero := sameHopf_eq_of_seedChartPhase a (Q a 0) (r 0)
      ((hQ a ha).1.2 0).1 (hr.1.2 0).1 ((hr.1.2 0).2.trans ((hQ a ha).1.2 0).2.symm)
      (by rw [horigin]; exact exactChartSeed_phase a s hs hsn ha) hphase
    exact sameSource_solenoidal_eq_of_mean_cell_origin v hv (Q a) r
      (hQ a ha).1.1 hr.1.1 (fun x => ((hQ a ha).1.2 x).1) (fun x => (hr.1.2 x).1)
      (hQ a ha).2.1 hr.2.1 (fun x => ((hQ a ha).1.2 x).2) (fun x => (hr.1.2 x).2)
      (hQ a ha).2.2 hr.2.2 _ hm hmr hzero
  · intro a b ha hb
    refine ⟨?_, fun x j => (hconn b hb x j).trans (hconn a ha x j).symm⟩
    funext x
    change exactChartSeed b s * star (Q₀ 0) * Q₀ x =
      seedChartTransition a b s * (exactChartSeed a s * star (Q₀ 0) * Q₀ x)
    rw [← mul_assoc (seedChartTransition a b s), ← mul_assoc (seedChartTransition a b s),
      (seedChartTransition_spec a b s hs hsn ha hb).2.2]

/-- Under the original source's first-jet accuracy, rescaling bounds and interior support
gap, the finite sector computation succeeds and its returned cells support the two analytic
Coulomb representatives. Both use the reference built from the same source data. -/
theorem exists_coulomb_atlas_of_source (v : SpatialPoint → SpatialPoint)
    (hv : ContDiff ℝ ∞ v) (hu : ∀ x, ‖v x‖ = 1) (hp : IsPeriodicField v)
    (source : RationalJetSource) (hs : OriginalFirstJetAccurate v source)
    (m₁ m₂ η : ℚ) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hη : 0 < η)
    (hb : SourceAllRescalingBounds v (m₁ : ℝ) (m₂ : ℝ))
    (B : Set SpatialPoint) (hB : ∀ x ∈ B, InFundamentalCube x)
    (μ : ℝ) (hμ : 0 < μ) (hgap : ∀ x ∈ B, ∀ z, OnCubeBoundary z → μ ≤ ‖x - z‖)
    (hoff : ∀ x y, InFundamentalCube x → InFundamentalCube y → x ∉ B → y ∉ B → v x = v y)
    (hmargin : 7 * (η : ℝ) ≤ μ / 2) :
    ∃ result Q, sourceMeanSectorExecution source m₁ m₂ = some result ∧
      IsCoulombAtlas v (fun j => (result.choices j).shift) Q := by
  have hjet := OriginalFirstJetAccurate.legacy v source hs
  have href := sourcePeriodicReference_spec v hv hu hp (originalFirstJetPair source 0) hjet
    m₁ m₂ η hη B hB μ hμ hgap hoff hmargin
  obtain ⟨result, hex, hc⟩ := sourceMeanSectorExecution_correct v hv hu hp source hs
    m₁ m₂ η hm₁ hm₂ hη hb B hB μ hμ hgap hoff hmargin
  obtain ⟨Q, hQ⟩ := coulomb_atlas_of_reference v hv _ href.2.1 href.1 result hc
  exact ⟨result, Q, hex, hQ⟩

/-- A lift selector defined even just on constant unit spins cannot have continuous evaluation
at the origin. The contradiction only uses unit norm and the Hopf equation there. -/
theorem no_origin_continuous_lift_selector (Q : UnitHopfSpin → QuaternionField)
    (hc : Continuous fun s => Q s 0)
    (hu : ∀ s, ‖Q s 0‖ = 1) (hh : ∀ s, hopf (Q s 0) = s.val) : False :=
  no_continuous_global_hopf_section (fun s => Q s 0) hc hu hh

end Qatlib.Concepts.EffectiveGauge.HopfAtlas
