/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Qatlib.Papers.SuperfoilLift19.QuantumCirc.LoopWinding

/-!
# Topological winding of a nonvanishing planar wave

[Musser2019Superfoil], p. 154502-2 and Fig. 1(b), measure the circulation
by phase winding around the foil. A wave maps the complement of its zero set
in the plane to the punctured complex plane. The normalized wave defines a
map to the phase circle, so winding is invariant under based homotopies in
that complement. A differentiable phase lift computes this same integer and
therefore the physical circulation.

See [the published article](https://doi.org/10.1103/PhysRevLett.123.154502).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfoilLift19.QuantumCirc

open Qatlib.Papers.SuperfoilLift19.QuantumCirc
open scoped unitInterval

/-- The planar fluid points where the wavefunction has a well-defined phase. -/
abbrev NonzeroRegion (wave : ℂ → ℂ) := {z : ℂ // wave z ≠ 0}

/-- The complex scalar used to normalize a nonzero wave is nonzero. -/
private theorem norm_cast_ne_zero {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) ≠ 0 := by
  exact_mod_cast norm_ne_zero_iff.mpr hz

/-- Normalizing the wave gives a continuous map to the unit circle on the
complement of the zero set. -/
def unitWave {wave : ℂ → ℂ} (hw : ContinuousOn wave {z | wave z ≠ 0}) :
    C(NonzeroRegion wave, Circle) where
  toFun z := ⟨wave z / (‖wave z‖ : ℂ), by
    change wave z / (‖wave z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr z.property)]⟩
  continuous_toFun := by
    have h : Continuous (fun z : NonzeroRegion wave => wave z) :=
      continuousOn_iff_continuous_domRestrict.mp hw
    exact (h.div (Complex.continuous_ofReal.comp h.norm)
      (fun z => norm_cast_ne_zero z.property)).subtype_mk _

/-- The underlying complex value of the normalized wave. -/
private theorem unitWave_coe {wave : ℂ → ℂ} (hw : ContinuousOn wave {z | wave z ≠ 0})
    (z : NonzeroRegion wave) : ((unitWave hw z : Circle) : ℂ) = wave z / (‖wave z‖ : ℂ) := by
  rfl

/-- The normalized wave viewed as an angle modulo its period. -/
def waveAngle {wave : ℂ → ℂ} (hw : ContinuousOn wave {z | wave z ≠ 0}) :
    C(NonzeroRegion wave, AddCircle (2 * Real.pi)) :=
  ⟨AddCircle.homeomorphCircle'.symm ∘ unitWave hw,
    AddCircle.homeomorphCircle'.symm.continuous.comp (unitWave hw).continuous⟩

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The phase winding is the fundamental-group degree of the image loop. -/
def waveWinding {wave : ℂ → ℂ} (hw : ContinuousOn wave {z | wave z ≠ 0})
    {z : NonzeroRegion wave} (γ : Path z z) : ℤ :=
  AddCircle.windingNumber (.of (.mk (γ.map (waveAngle hw).continuous)))

/-- A based deformation of a loop through nonzero fluid points preserves the
integer phase winding. -/
theorem wave_winding_eq_of_homotopic {wave : ℂ → ℂ}
    (hw : ContinuousOn wave {z | wave z ≠ 0}) {z : NonzeroRegion wave}
    {γ δ : Path z z} (h : γ.Homotopic δ) :
    waveWinding hw γ = waveWinding hw δ := by
  unfold waveWinding
  rw [Path.Homotopic.Quotient.eq.mpr (h.map (waveAngle hw))]

/-- Every continuous real phase lifting of the normalized wave loop computes
the topological winding. The endpoint increment has period `2π`. -/
theorem phase_increment_eq_wave_winding {wave : ℂ → ℂ}
    (hw : ContinuousOn wave {z | wave z ≠ 0}) {z : NonzeroRegion wave}
    (γ : Path z z) (θ : C(I, ℝ))
    (hphase : ∀ t : I, wave (γ t) = (‖wave (γ t)‖ : ℂ) * phaseFactor (θ t)) :
    θ 1 - θ 0 = 2 * Real.pi * (waveWinding hw γ : ℝ) := by
  have hlift : (fun s : ℝ => (s : AddCircle (2 * Real.pi))) ∘ θ =
      γ.map (waveAngle hw).continuous := by
    funext t
    change (θ t : AddCircle (2 * Real.pi)) = AddCircle.homeomorphCircle'.symm (unitWave hw (γ t))
    apply AddCircle.homeomorphCircle'.injective
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
    apply Subtype.ext
    have hnormalized : phaseFactor (θ t) = wave (γ t) / (‖wave (γ t)‖ : ℂ) :=
      (eq_div_iff (norm_cast_ne_zero (γ t).property)).mpr
        ((mul_comm _ _).trans (hphase t).symm)
    simpa only [Circle.coe_exp, phaseFactor, unitWave_coe] using hnormalized
  have h := AddCircle.windingNumber_eq_div _ θ hlift
  change (waveWinding hw γ : ℝ) = (θ 1 - θ 0) / (2 * Real.pi) at h
  exact ((eq_div_iff (by positivity)).mp h).symm.trans (mul_comm _ _)

/-- For a differentiable representative of the loop on a real window, the
Madelung current integral equals the circulation quantum times the
topological winding of the normalized wave. -/
theorem current_circulation_eq_wave_winding {wave : ℂ → ℂ}
    (hw : ContinuousOn wave {z | wave z ≠ 0}) {z : NonzeroRegion wave}
    (γ : Path z z) {A B : ℝ} (hA : A < 0) (hB : 1 < B) {c dc : ℝ → ℂ}
    (hγ : ∀ t : I, c t = wave (γ t))
    (hc : ∀ t ∈ Set.Ioo A B, HasDerivAt c (dc t) t)
    (hdc : ContinuousOn dc (Set.Ioo A B))
    (hne : ∀ t ∈ Set.Ioo A B, c t ≠ 0) (hbar mass : ℝ) :
    (∫ t in (0 : ℝ)..1, (hbar / mass) * angularVelocity c dc t) =
      quantizedCirculation hbar mass (waveWinding hw γ) := by
  obtain ⟨θ, hθ, hpolar, -⟩ :=
    exists_phase_lift hA zero_le_one hB hc hdc hne
  have hcont : ContinuousOn θ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hθ t ht).continuousAt.continuousWithinAt
  let lift : C(I, ℝ) := ⟨fun t => θ t, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hwind := phase_increment_eq_wave_winding hw γ lift (fun t => by
    rw [← hγ t]
    exact hpolar t t.property)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo A B := fun _ ht =>
    ⟨hA.trans_le ht.1, ht.2.trans_lt hB⟩
  have hcc : ContinuousOn c (Set.Ioo A B) :=
    fun t ht => (hc t ht).continuousAt.continuousWithinAt
  have hang : ContinuousOn (angularVelocity c dc) (Set.Ioo A B) :=
    Complex.continuous_im.comp_continuousOn (hdc.div hcc hne)
  have hint : IntervalIntegrable (angularVelocity c dc) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hang.mono hsub
  exact phase_integral_quantized hbar mass 0 1 θ _ (waveWinding hw γ)
    (fun t ht => hθ t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)) hint hwind

end Qatlib.Papers.SuperfoilLift19.QuantumCirc
