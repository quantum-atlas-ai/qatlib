/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.AdiabaticEndpoint
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockAdiabaticBound
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPathBounds
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryDynamics
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryReduction
public import Qatlib.Papers.AdiabEquiv04.MainResults.IntervalKato
public import Qatlib.Papers.AdiabEquiv04.MainResults.LateClockGap

@[expose] public section

/-!
# Preparing the normalized physical history state

For [AharonovEtAl2007Adiabatic], Claim 3.9, the corrected physical Hamiltonian
evolves the all-zero input to a state close to the normalized history state
up to phase. The comparison dynamics stays in the instantaneous rank-one
ground space of the reduced clock path. The uniform inverse-square gap
gives an inverse-duration error whose numerator grows as the sixth power
of the clock length.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabBounds06.MainResults
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.SpectralGap
  (HS0_zero S0Init_eq_diagonal S0Init_isPositive)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The normalized constant vector in the reduced clock basis. -/
private def uniformClock (L : ℕ) : Vector (Fin (L + 1)) :=
  fun _ => (↑((Real.sqrt ((L : ℝ) + 1))⁻¹) : ℂ)

/-- The initial coordinate vector is the standard unit vector at time zero. -/
private theorem clock_basis_zero_eq_single (L : ℕ) :
    basisKet (0 : Fin (L + 1)) = Pi.single 0 (1 : ℂ) := by
  ext j
  by_cases h : j = 0 <;> simp [basisKet, h]

/-- The constant clock vector has unit coordinate norm. -/
private theorem uniform_clock_normalized (L : ℕ) : IsNormalized (uniformClock L) := by
  have hN : 0 < (L : ℝ) + 1 := by positivity
  simp only [IsNormalized, normSq, uniformClock, Complex.normSq_ofReal, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← pow_two, inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']

/-- The normalized all-zero clock vector is annihilated by the initial clock Hamiltonian. -/
private theorem initial_clock_annihilates (L : ℕ) :
    (HS0 L 0).mat *ᵥ basisKet (0 : Fin (L + 1)) = 0 := by
  rw [HS0_zero, S0Init_eq_diagonal, clock_basis_zero_eq_single, diagonal_mulVec_single]
  simp

/-- At the final endpoint the clock Hamiltonian is half the Gram matrix of
clock differences, so its Rayleigh form is nonnegative. -/
private theorem final_clock_rayleigh_nonneg (L : ℕ) (hL : 1 ≤ L)
    (x : Vector (Fin (L + 1))) : 0 ≤ rayleigh (HS0 L 1).mat x := by
  have hH : (HS0 L 1).mat = S0Final L := by
    change ((↑((1 : ℝ) - 1) : ℂ) • S0Init L) + ((1 : ℝ) : ℂ) • S0Final L = _
    simp
  rw [hH, final_eq_gram L hL, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    ← Complex.ofReal_div, rayleigh_real_smul]
  apply mul_nonneg (by norm_num)
  have h := (posSemidef_conjTranspose_mul_self (clockDiff L)).dotProduct_mulVec_nonneg x
  exact (Complex.nonneg_iff.mp h).1

/-- The constant clock vector has zero difference across every clock edge. -/
private theorem final_clock_annihilates (L : ℕ) (hL : 1 ≤ L) :
    (HS0 L 1).mat *ᵥ uniformClock L = 0 := by
  have hH : (HS0 L 1).mat = S0Final L := by
    change ((↑((1 : ℝ) - 1) : ℂ) • S0Init L) + ((1 : ℝ) : ℂ) • S0Final L = _
    simp
  have hDiff : clockDiff L *ᵥ uniformClock L = 0 := by
    ext l
    simp [Matrix.mulVec, dotProduct, clockDiff, sub_mul, Finset.sum_sub_distrib, ite_mul,
      uniformClock]
  rw [hH, final_eq_gram L hL, smul_mulVec, ← mulVec_mulVec, hDiff, mulVec_zero, smul_zero]

/-- For a positive reduced clock Hamiltonian, a normalized zero mode
belongs to the canonical ground projection. -/
private theorem clock_projection_fixes_zero {L : ℕ}
    (h2 : 2 ≤ Fintype.card (Fin (L + 1))) (s γ : ℝ) (hγ : 0 < γ)
    (hgap : γ ≤ spectralGap (HS0 L s) h2) (x : Vector (Fin (L + 1)))
    (hx : IsNormalized x) (hK : (HS0 L s).mat *ᵥ x = 0)
    (hPos : ∀ y, 0 ≤ rayleigh (HS0 L s).mat y) :
    adjugateGroundProjection (HS0 L s) (by omega) *ᵥ x = x := by
  have hRayleigh : rayleigh (HS0 L s).mat x = 0 := by
    rw [rayleigh, hK, dotProduct_zero, Complex.zero_re]
  have hxGround : IsGroundVector (HS0 L s) x := ⟨hx, fun y _ => hRayleigh ▸ hPos y⟩
  have hE : groundEnergy (HS0 L s) (by omega) = 0 :=
    (rayleigh_of_groundVector (HS0 L s) (by omega) x hxGround).symm.trans hRayleigh
  let P := adjugateGroundProjection (HS0 L s) (by omega)
  let A := (HS0 L s).mat - (groundEnergy (HS0 L s) (by omega) : ℂ) • 1
  let R := clockReducedResolvent L h2 s
  have hAx : A *ᵥ x = 0 := by
    dsimp only [A]
    rw [hE]
    simpa using hK
  have hRA : R * A = 1 - P :=
    (reduced_clock_resolvent_data L h2 s γ hγ hgap).2.2.1.self_of_nhds.2.1
  have h := congrArg (fun M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ => M *ᵥ x) hRA
  simp only [← mulVec_mulVec, hAx, mulVec_zero, sub_mulVec, one_mulVec] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- The physical history embedding maps time zero to the all-zero input. -/
private theorem history_embed_first {n L : ℕ} (gates : GateSeq n) :
    historyEmbedding (L := L) gates *ᵥ basisKet (0 : Fin (L + 1)) = zeroTotal n L := by
  rw [clock_basis_zero_eq_single, mulVec_single_one]
  exact gamma_zero n L gates

/-- The physical history embedding maps the constant clock vector to the
normalized history state of the circuit. -/
private theorem history_embed_uniform {n L : ℕ} (gates : GateSeq n) :
    historyEmbedding (L := L) gates *ᵥ uniformClock L = historyState gates := by
  ext p
  simp only [Matrix.mulVec, dotProduct, historyEmbedding, uniformClock, historyState,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Complex.ofReal_inv]
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm (gamma (L := L) gates l p) ((↑(Real.sqrt ((L : ℝ) + 1)) : ℂ)⁻¹)

/-- On the actual reduced clock path, the same comparison evolution used by
the wave bound transports the initial canonical ground projection. -/
private theorem clock_kato {L : ℕ} (h2 : 2 ≤ Fintype.card (Fin (L + 1)))
    (τ γ : ℝ) (hγ : 0 < γ) (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ ≤ spectralGap (HS0 L s) h2) :
    let clip := fun u : ℝ => (Set.projIcc 0 1 (by norm_num) u : ℝ)
    let H := fun u => (HS0 L u).mat
    let P := fun u => adjugateGroundProjection (HS0 L u) (by omega)
    let V := clockProjectionVelocity L h2
    let W := UτA τ H (P ∘ clip) (V ∘ clip) 1
    W ∈ unitaryGroup (Fin (L + 1)) ℂ ∧ W * P 0 = P 1 * W := by
  intro clip H P V W
  have hAt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    reduced_clock_adiabatic_point L h2 u γ hγ (hgap u hu)
  have hSpec (u : ℝ) (hu : 0 < spectralGap (HS0 L u) h2) :=
    adjugate_ground_projection_spec (HS0 L u) h2 hu
  have hClipMem (u : ℝ) : clip u ∈ Set.Icc 0 1 :=
    (Set.projIcc (0 : ℝ) 1 (by norm_num) u).property
  have hClipEq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : clip u = u := by
    change (Set.projIcc (0 : ℝ) 1 (by norm_num) u : ℝ) = u
    rw [Set.projIcc_of_mem _ hu]
  have hClip : Continuous clip := continuous_subtype_val.comp continuous_projIcc
  have hHc : Continuous H := by
    change Continuous (fun u => (HS0 L u).mat)
    simp_rw [reduced_clock_matrix_eq_affine]
    fun_prop
  have hP : ContinuousOn P (Set.Icc 0 1) := fun u hu =>
    (hAt u hu).1.continuousAt.continuousWithinAt
  have hV : ContinuousOn V (Set.Icc 0 1) := fun u hu =>
    (hAt u hu).2.2.2.1.continuousAt.continuousWithinAt
  have hPc : Continuous (P ∘ clip) := hP.comp_continuous hClip hClipMem
  have hVc : Continuous (V ∘ clip) := hV.comp_continuous hClip hClipMem
  have hPh (u : ℝ) : ((P ∘ clip) u)ᴴ = (P ∘ clip) u :=
    (hAt (clip u) (hClipMem u)).2.1
  have hVh (u : ℝ) : ((V ∘ clip) u)ᴴ = (V ∘ clip) u :=
    (hAt (clip u) (hClipMem u)).2.2.2.2.1
  refine ⟨UτA_mem_unitary τ H _ _ (fun u => (HS0 L u).herm) hPh hVh hHc hPc hVc 1, ?_⟩
  apply adiabatic_intertwining_on_interval τ 1 (by norm_num) H P _ _
    (fun u => (HS0 L u).herm) hPh hVh hHc hPc hVc
  · intro u hu
    change P (clip u) = P u
    rw [hClipEq u hu]
  · intro u hu
    change HasDerivAt P (V (clip u)) u
    rw [hClipEq u hu]
    exact (hAt u hu).2.2.1
  · intro u hu
    have h := hSpec u (hγ.trans_le (hgap u hu))
    exact h.2.2.2.2.1.trans h.2.2.2.2.2.symm
  · intro u hu
    filter_upwards [reduced_clock_gap_eventually_positive L h2 u (hγ.trans_le (hgap u hu))]
      with v hv
    exact (hSpec v hv).2.1

/-- The physical evolution of Eq. (4) from the all-zero input is close
to the normalized history state up to global phase. For the rescaled
time variable, the error is at most `7344 * L^6 / |τ|`. Its operator
uses the sign convention of `orderedEvolution`. -/
theorem source_history_adiabatic_bound {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (τ : ℝ) (hτ : τ ≠ 0) :
    PhaseClose
      (orderedEvolution (fun u => (Complex.I * (τ : ℂ)) • (sourcePath n L hL gates u).mat)
        0 1 *ᵥ zeroTotal n L) (historyState gates) (7344 * (L : ℝ) ^ 6 / |τ|) := by
  have h2 : 2 ≤ Fintype.card (Fin (L + 1)) := by
    rw [Fintype.card_fin]
    omega
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : 0 < (L : ℝ) := by linarith
  let γ := 1 / (6 * (L : ℝ) ^ 2)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (L : ℝ) ^ 2)).2
    nlinarith only [hLr, sq_nonneg ((L : ℝ) - 1)]
  have hGap (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : γ ≤ spectralGap (HS0 L s) h2 := by
    obtain ⟨_, hh⟩ := uniform_clock_gap L (by omega) s hs.1 hs.2
    exact hh
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  let x := basisKet (0 : Fin (L + 1))
  let y := uniformClock L
  let H := fun u => (HS0 L u).mat
  let P := fun u => adjugateGroundProjection (HS0 L u) (by omega)
  let V := clockProjectionVelocity L h2
  let clip := fun u : ℝ => (Set.projIcc 0 1 (by norm_num) u : ℝ)
  let U := Uτ τ H 1
  let W := UτA τ H (P ∘ clip) (V ∘ clip) 1
  have hX : IsNormalized x := isNormalized_basisKet _
  have hY : IsNormalized y := uniform_clock_normalized L
  have hPX : P 0 *ᵥ x = x :=
    clock_projection_fixes_zero h2 0 γ hγ (hGap 0 h0) x hX (initial_clock_annihilates L) (by
      intro a
      rw [HS0_zero]
      exact S0Init_isPositive L a)
  have hPY : P 1 *ᵥ y = y :=
    clock_projection_fixes_zero h2 1 γ hγ (hGap 1 h1) y hY (final_clock_annihilates L (by omega))
      (final_clock_rayleigh_nonneg L (by omega))
  have hRank : (P 1).rank = 1 :=
    (adjugate_ground_projection_spec (HS0 L 1) h2 (hγ.trans_le (hGap 1 h1))).2.2.2.1
  obtain ⟨hUnit, hKato⟩ := clock_kato h2 τ γ hγ hGap
  obtain ⟨z, hz, hErr⟩ :=
    phase_close_of_wave_operator U W (P 0) (P 1) hUnit hRank hKato x y hX hY hPX hPY
  let d := ‖S0Final L - S0Init L‖
  have hd : d ≤ 1 := reduced_clock_drive_norm L
  have hd0 : 0 ≤ d := norm_nonneg _
  have hWave : ‖Wᴴ * U - 1‖ ≤
      (2 * (d / γ ^ 2) + 1 * (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))) / |τ| :=
    reduced_clock_wave_operator_bound L h2 τ γ 1 hτ hγ h1 hGap
  have hClockBound : 2 * (d / γ ^ 2) + 1 * (30 * d ^ 2 / γ ^ 3 + (2 * d / γ) * (d / γ ^ 2))
      ≤ 7344 * (L : ℝ) ^ 6 := by
    have hγ₂ : γ ^ 3 ≤ γ ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg γ) hγ1
    have hratio : d / γ ^ 2 ≤ 1 / γ ^ 3 :=
      (div_le_div_of_nonneg_right hd (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hγ₂)
    have hterm₁ : 30 * d ^ 2 / γ ^ 3 ≤ 30 / γ ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)]
    have hterm₂ : (2 * d / γ) * (d / γ ^ 2) ≤ 2 / γ ^ 3 := by
      have hdd : d ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)]
      have hEq : (2 * d / γ) * (d / γ ^ 2) = 2 * d ^ 2 / γ ^ 3 := by
        field_simp [hγ.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hconstant : 34 / γ ^ 3 = 7344 * (L : ℝ) ^ 6 := by
      dsimp [γ]
      field_simp [hLpos.ne']
      ring
    calc
      _ ≤ 2 * (1 / γ ^ 3) + 1 * (30 / γ ^ 3 + 2 / γ ^ 3) := by gcongr
      _ = _ := by rw [← hconstant]; ring
  let Hphysical := fun u => (sourcePath n L hL gates u).mat
  let E := historyEmbedding (L := L) gates
  have hPhysC : Continuous Hphysical := by
    change Continuous (fun u : ℝ => (↑(1 - u) : ℂ) • (Hinit n L hL).mat +
      (u : ℂ) • (sourceFinal n L hL gates).mat)
    fun_prop
  have hClockC : Continuous H := by
    change Continuous (fun u => (HS0 L u).mat)
    simp_rw [reduced_clock_matrix_eq_affine]
    fun_prop
  have hLift := schrodinger_history_error Hphysical H hPhysC hClockC E
    (source_path_history_intertwines hL gates) (history_embedding_isometry gates) τ 0 1 x y z
  rw [history_embed_first gates, history_embed_uniform gates] at hLift
  exact ⟨z, hz, hLift.trans_le (hErr.trans (hWave.trans (div_le_div_of_nonneg_right hClockBound
    (abs_nonneg τ))))⟩

/-- The accuracy part of Claim 3.9 for the five-local source path.
An absolute time scale of at least `7344 * L^6 / ε` suffices, giving
the stated sweep-time form with `δ = 1`. -/
theorem source_history_adiabatic_error {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (τ ε : ℝ) (hε : 0 < ε) (hτ : 7344 * (L : ℝ) ^ 6 / ε ≤ |τ|) :
    PhaseClose
      (orderedEvolution (fun u => (Complex.I * (τ : ℂ)) • (sourcePath n L hL gates u).mat)
        0 1 *ᵥ zeroTotal n L) (historyState gates) ε := by
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hτ0 : 0 < |τ| := (by positivity : 0 < 7344 * (L : ℝ) ^ 6 / ε).trans_le hτ
  obtain ⟨z, hz, hErr⟩ := source_history_adiabatic_bound hL gates τ (abs_pos.mp hτ0)
  have hBound : 7344 * (L : ℝ) ^ 6 / |τ| ≤ ε := by
    apply (div_le_iff₀ hτ0).2
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).1 hτ
  exact ⟨z, hz, hErr.trans hBound⟩

/-- With physical duration `T`, the sign from §2.1 of
[AharonovEtAl2007Adiabatic] corresponds to `τ = -T` in the ordered evolution.
The final state at the end of the unit rescaled interval satisfies Claim 3.9's
accuracy bound with `δ = 1`. -/
theorem source_history_adiabatic_duration {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (T ε : ℝ) (hε : 0 < ε) (hT : 7344 * (L : ℝ) ^ 6 / ε ≤ T) :
    PhaseClose
      (orderedEvolution (fun u => (-(Complex.I * (T : ℂ))) • (sourcePath n L hL gates u).mat)
        0 1 *ᵥ zeroTotal n L) (historyState gates) ε := by
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hTpos : 0 < T := (by positivity : 0 < 7344 * (L : ℝ) ^ 6 / ε).trans_le hT
  have hscale : 7344 * (L : ℝ) ^ 6 / ε ≤ |(-T)| := by
    simpa only [abs_neg, abs_of_pos hTpos] using hT
  simpa only [Complex.ofReal_neg, mul_neg] using
    source_history_adiabatic_error hL gates (-T) ε hε hscale

end Qatlib.Papers.AdiabEquiv04.MainResults
