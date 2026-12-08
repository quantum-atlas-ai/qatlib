/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.AdiabaticWaveBound
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockResolventPath
public import Qatlib.Papers.AdiabEquiv04.MainResults.ProjectionResolventAlgebra
public import Qatlib.Papers.AdiabEquiv04.MainResults.ReducedResolventDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Quantitative comparison of the clock evolutions

For [AharonovEtAl2007Adiabatic], Claim 3.9, the reduced clock Hamiltonian,
its canonical ground projection and its complementary resolvent give
the pointwise commutator data on the entire source interval. The same
data bound the wave operator of the actual time-ordered evolution.
The comparison projection and velocity are extended continuously by
projection to the source interval. The bound applies before identifying
the comparison endpoint with the circuit history state.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ContDiff
open Qatlib.Papers.AdiabBounds06.MainResults (IsProj isProj_norm_le_one commutator waveOperator)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The clock projection velocity computed from the actual complementary
resolvent and the endpoint drive. -/
def clockProjectionVelocity (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1))) (s : ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  let P := adjugateGroundProjection (HS0 L s) (by omega)
  let R := clockReducedResolvent L h2 s
  let B := S0Final L - S0Init L
  Neg.neg (R * B * P + P * B * R)

/-- The clock commutator solution formed from the projection velocity
and complementary resolvent. -/
def clockAdiabaticCorrector (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1))) (s : ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  let P := adjugateGroundProjection (HS0 L s) (by omega)
  let R := clockReducedResolvent L h2 s
  let V := clockProjectionVelocity L h2 s
  R * V * P + P * V * R

/-- At any gapped point of the reduced clock path, the canonical
projection, velocity, corrector and their norm bounds satisfy the
hypotheses of the wave-operator estimate. -/
theorem reduced_clock_adiabatic_point (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1)))
    (s γ : ℝ) (hγ : 0 < γ) (hgap : γ ≤ spectralGap (HS0 L s) h2) :
    let H := fun t => (HS0 L t).mat
    let P := fun t => adjugateGroundProjection (HS0 L t) (by omega)
    let V := clockProjectionVelocity L h2
    let X := clockAdiabaticCorrector L h2
    let d := ‖S0Final L - S0Init L‖
    ContDiffAt ℝ ∞ P s ∧ (P s)ᴴ = P s ∧ HasDerivAt P (V s) s ∧
      ContDiffAt ℝ ∞ V s ∧ (V s)ᴴ = V s ∧ ContDiffAt ℝ ∞ X s ∧
      ‖X s‖ ≤ d / γ ^ 2 ∧ ‖deriv X s‖ ≤ 30 * d ^ 2 / γ ^ 3 ∧
      commutator (H s) (X s) = commutator (V s) (P s) ∧
      ‖commutator (V s) (P s)‖ ≤ 2 * d / γ := by
  intro H P V X d
  let E := fun t => groundEnergy (HS0 L t) (by omega)
  let A := fun t => H t - (E t : ℂ) • 1
  let R := clockReducedResolvent L h2
  let B := S0Final L - S0Init L
  have hpos : 0 < spectralGap (HS0 L s) h2 := hγ.trans_le hgap
  have hH : ContDiffAt ℝ ∞ H s := by
    change ContDiffAt ℝ ∞ (fun t => (HS0 L t).mat) s
    simp_rw [reduced_clock_matrix_eq_affine]
    fun_prop
  have hP : ContDiffAt ℝ ∞ P s :=
    ground_projection_contDiffAt_of_gap (HS0 L) h2 s hH hpos
  have hE : ContDiffAt ℝ ∞ E s := reduced_clock_ground_energy_contDiffAt L s h2 hpos
  have hEDeriv : HasDerivAt E (deriv E s) s := (hE.differentiableAt (by simp)).hasDerivAt
  have hShift := reduced_clock_shift_hasDerivAt L h2 s (deriv E s) hEDeriv
  have hADeriv : HasDerivAt A (B - Complex.ofReal (deriv E s) • 1) s := hShift.1
  have hADNorm : ‖B - Complex.ofReal (deriv E s) • 1‖ ≤ 2 * d := hShift.2
  obtain ⟨hR, hRn, hNearR, _⟩ := reduced_clock_resolvent_data L h2 s γ hγ hgap
  have hRNorm : ‖R s‖ ≤ 1 / γ := hRn
  have hNear : ∀ᶠ t in 𝓝 s, A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
      P t * R t = 0 ∧ R t * P t = 0 := hNearR
  obtain ⟨hAR, hRA, hPR, hRP⟩ := hNear.self_of_nhds
  have hGround : ∀ᶠ t in 𝓝 s, IsProj (P t) ∧ A t * P t = 0 ∧ P t * A t = 0 := by
    filter_upwards [reduced_clock_gap_eventually_positive L h2 s hpos] with t ht
    have g := adjugate_ground_projection_spec (HS0 L t) h2 ht
    have hl : H t * P t = (E t : ℂ) • P t := g.2.2.2.2.1
    have hr : P t * H t = (E t : ℂ) • P t := g.2.2.2.2.2
    refine ⟨⟨g.2.1, g.2.2.1⟩, ?_, ?_⟩
    · change (H t - (E t : ℂ) • 1) * P t = 0
      rw [sub_mul, Matrix.smul_mul, one_mul, hl, sub_self]
    · change P t * (H t - (E t : ℂ) • 1) = 0
      rw [mul_sub, Matrix.mul_smul, mul_one, hr, sub_self]
  obtain ⟨hProj, hAP, hPA⟩ := hGround.self_of_nhds
  have hPD : HasDerivAt P (deriv P s) s := (hP.differentiableAt (by simp)).hasDerivAt
  have hVelocity : deriv P s = V s := by
    change deriv P s = -(R s * B * P s + P s * B * R s)
    exact projection_derivative_of_complementary_inverse A P B (deriv P s) (R s)
      (Complex.ofReal (deriv E s)) s hADeriv hPD (hGround.mono fun _ h => h.1.1)
      (hGround.mono fun _ h => h.2.1) (hGround.mono fun _ h => h.2.2)
      hAR hRA hPR hRP
  have hPV : HasDerivAt P (V s) s := hVelocity ▸ hPD
  have hVstar : (V s)ᴴ = V s := by
    have hh : HasDerivAt (fun t => (P t)ᴴ) ((V s)ᴴ) s := by
      simpa only [Matrix.star_eq_conjTranspose] using hPV.star
    exact (hh.congr_of_eventuallyEq (hGround.mono fun _ h => h.1.2.symm)).unique hPV
  have hV : ContDiffAt ℝ ∞ V s := by
    change ContDiffAt ℝ ∞ (fun t => -(R t * B * P t + P t * B * R t)) s
    fun_prop
  have hX : ContDiffAt ℝ ∞ X s := by
    change ContDiffAt ℝ ∞ (fun t => R t * V t * P t + P t * V t * R t) s
    fun_prop
  have hVNorm : ‖V s‖ ≤ d / γ := by
    change ‖-(R s * B * P s + P s * B * R s)‖ ≤ d / γ
    rw [norm_neg]
    have h := complementary_offdiag_norm_le (P s) (R s) B hProj hPR hRP (1 / γ) hRNorm
    convert h using 1
    change d / γ = 1 / γ * d
    ring
  have hXNorm : ‖X s‖ ≤ d / γ ^ 2 := by
    change ‖R s * V s * P s + P s * V s * R s‖ ≤ _
    calc
      _ ≤ 1 / γ * ‖V s‖ :=
        complementary_offdiag_norm_le (P s) (R s) (V s) hProj hPR hRP (1 / γ) hRNorm
      _ ≤ 1 / γ * (d / γ) := mul_le_mul_of_nonneg_left hVNorm (one_div_nonneg.mpr hγ.le)
      _ = _ := by ring
  have hRD : HasDerivAt R (deriv R s) s := (hR.differentiableAt (by simp)).hasDerivAt
  have hPNorm := isProj_norm_le_one hProj
  obtain ⟨Xdot, hXD, hXDNorm⟩ := affine_adiabatic_commutator_derivative_bound
    A P R (B - Complex.ofReal (deriv E s) • 1) (V s) (deriv R s) B s γ d hγ hADeriv hPV hRD
    (hNear.mono fun _ h => h.2.1) hAR (hNear.mono fun _ h => h.2.2.2)
    rfl hADNorm le_rfl hPNorm hRNorm hVNorm
  have hXD' : HasDerivAt X Xdot s := hXD
  have hComm : commutator (H s) (X s) = commutator (V s) (P s) := by
    have heq : H s = A s + (E s : ℂ) • 1 := by
      change H s = H s - (E s : ℂ) • 1 + (E s : ℂ) • 1
      abel
    rw [heq]
    exact complementary_commutator_solution (A s) (P s) (R s) (V s) (E s : ℂ)
      hAP hPA hAR hRA
  have hCNorm : ‖commutator (V s) (P s)‖ ≤ 2 * d / γ := by
    change ‖V s * P s - P s * V s‖ ≤ _
    calc
      _ ≤ ‖V s * P s‖ + ‖P s * V s‖ := norm_sub_le _ _
      _ ≤ ‖V s‖ + ‖V s‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hPNorm))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hPNorm))
      _ ≤ 2 * d / γ := by rw [mul_div_assoc, two_mul]; exact add_le_add hVNorm hVNorm
  exact ⟨hP, hProj.2, hPV, hV, hVstar, hX, hXNorm,
    hXD'.deriv.symm ▸ hXDNorm, hComm, hCNorm⟩

/-- For every time in the source interval, the wave operator for the
actual clock evolution satisfies the explicit inverse-time bound.
The projector and velocity are extended continuously by clipping to
`[0,1]`, where both agree with the actual clock data. -/
theorem reduced_clock_wave_operator_bound (L : ℕ)
    (h2 : 2 ≤ Fintype.card (Fin (L + 1))) (τ γ t : ℝ) (hτ : τ ≠ 0) (hγ : 0 < γ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ ≤ spectralGap (HS0 L s) h2) :
    let clip := fun u : ℝ => (Set.projIcc 0 1 (by norm_num) u : ℝ)
    let H := fun u => (HS0 L u).mat
    let P := fun u => adjugateGroundProjection (HS0 L (clip u)) (by omega)
    let V := fun u => clockProjectionVelocity L h2 (clip u)
    let d := ‖S0Final L - S0Init L‖
    ‖waveOperator τ H P V t - 1‖ ≤
      (2 * (d / γ ^ 2) + t * (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))) / |τ| := by
  intro clip H P V d
  let P₀ := fun u => adjugateGroundProjection (HS0 L u) (by omega)
  let V₀ := clockProjectionVelocity L h2
  let X := clockAdiabaticCorrector L h2
  have hclipMem (u : ℝ) : clip u ∈ Set.Icc 0 1 :=
    (Set.projIcc (0 : ℝ) 1 (by norm_num) u).property
  have hclip_eq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : clip u = u := by
    change (Set.projIcc (0 : ℝ) 1 (by norm_num) u : ℝ) = u
    rw [Set.projIcc_of_mem _ hu]
  have hclip : Continuous clip := continuous_subtype_val.comp continuous_projIcc
  have hAt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    reduced_clock_adiabatic_point L h2 u γ hγ (hgap u hu)
  have hH : Continuous H := by
    change Continuous (fun u => (HS0 L u).mat)
    simp_rw [reduced_clock_matrix_eq_affine]
    fun_prop
  have hP₀ : ContinuousOn P₀ (Set.Icc 0 1) := fun u hu =>
    (hAt u hu).1.continuousAt.continuousWithinAt
  have hV₀ : ContinuousOn V₀ (Set.Icc 0 1) := fun u hu =>
    (hAt u hu).2.2.2.1.continuousAt.continuousWithinAt
  have hP : Continuous P := hP₀.comp_continuous hclip hclipMem
  have hV : Continuous V := hV₀.comp_continuous hclip hclipMem
  have hPstar (u : ℝ) : (P u)ᴴ = P u := (hAt (clip u) (hclipMem u)).2.1
  have hVstar (u : ℝ) : (V u)ᴴ = V u := (hAt (clip u) (hclipMem u)).2.2.2.2.1
  have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hsub' : Set.uIcc 0 t ⊆ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le ht.1]
  have hXd : ∀ u ∈ Set.uIcc 0 t, HasDerivAt X (deriv X u) u := by
    intro u hu
    obtain ⟨_, _, _, _, _, hXC, _, _, _, _⟩ := hAt u (hsub' hu)
    exact (hXC.differentiableAt (by simp)).hasDerivAt
  have hXdc : ContinuousOn (deriv X) (Set.uIcc 0 t) := by
    intro u hu
    obtain ⟨_, _, _, _, _, hXC, _, _, _, _⟩ := hAt u (hsub' hu)
    have hc : ContDiffAt ℝ 0 (deriv X) u := hXC.derivWithin (by simp)
    exact hc.continuousAt.continuousWithinAt
  have hComm (u : ℝ) (hu : u ∈ Set.uIcc 0 t) :
      commutator (H u) (X u) = commutator (V u) (P u) := by
    have hu' := hsub' hu
    obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ := hAt u hu'
    change commutator (H u) (X u) = commutator (V₀ (clip u)) (P₀ (clip u))
    rw [hclip_eq u hu']
    exact hc
  have hM (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖X u‖ ≤ d / γ ^ 2 := by
    obtain ⟨_, _, _, _, _, _, hx, _, _, _⟩ := hAt u (hsub hu)
    exact hx
  have hD (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖deriv X u‖ ≤ 30 * d ^ 2 / γ ^ 3 := by
    obtain ⟨_, _, _, _, _, _, _, hx, _, _⟩ := hAt u (hsub hu)
    exact hx
  have hK (u : ℝ) (hu : u ∈ Set.Icc 0 t) : ‖commutator (V u) (P u)‖ ≤ 2 * d / γ := by
    have hu' := hsub hu
    obtain ⟨_, _, _, _, _, _, _, _, _, hk⟩ := hAt u hu'
    change ‖commutator (V₀ (clip u)) (P₀ (clip u))‖ ≤ _
    rw [hclip_eq u hu']
    exact hk
  exact wave_operator_norm_le_of_commutator τ hτ H P V X (deriv X)
    (fun u => (HS0 L u).herm) hPstar hVstar hH hP hV t
    (d / γ ^ 2) (30 * d ^ 2 / γ ^ 3) (2 * d / γ)
    hXd hXdc hComm ht.1 hM hD hK

end Qatlib.Papers.AdiabEquiv04.MainResults
