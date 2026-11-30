/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
public import Qatlib.Papers.QMonteCarlo22.MainResults.Eigenphase.ConcreteWalk
public import Qatlib.Papers.QMonteCarlo22.MainResults.Eigenphase.Concentration

/-!
# Phase concentration for the finite Monte Carlo walk

For a finite real payoff law, the walk identity relates the eigenbasis coordinates
of the starting state and the normalized tilted state. This gives the two
haversine moments and the concentration bounds of
[Kothari and O'Donnell, §§3.4–3.5](https://arxiv.org/abs/2208.07544v1).
The spectral representation is supplied as an isometric diagonalization of the
concrete walk. The decision bound takes a coupling to an approximate phase readout
as input.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open Qatlib.Papers.QMonteCarlo22.MainResults.Eigenphase
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.QMonteCarlo22.MainResults.WalkPhaseConcentration

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Embed a payoff as the Euclidean vector of probability-weighted amplitudes. -/
noncomputable def payoffState (p : ι → ℝ) (z : ι → ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (ket p z)

/-- An isometric change to phase coordinates which intertwines the finite walk
on the span of the supported outcome amplitudes. -/
structure WalkSpectrum (p y : ι → ℝ) where
  /-- The change of orthonormal coordinates. -/
  repr : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ J
  /-- Real phases of the diagonal walk. -/
  phase : J → ℝ
  /-- The diagonal action in these coordinates for every encoded payoff. -/
  diagonalizes : ∀ (z : ι → ℂ) (j : J),
    repr (payoffState p (walkU p y z)) j = phaseCoeff (phase j) * repr (payoffState p z) j

/-- The starting vector in the eigenbasis. -/
noncomputable def startCoords {p y : ι → ℝ} (W : WalkSpectrum (J := J) p y) : J → ℂ :=
  (W.repr (payoffState p oneVar)).ofLp

/-- The coordinates of the tilted state divided by its Euclidean length. -/
noncomputable def tiltedCoords {p y : ι → ℝ} (W : WalkSpectrum (J := J) p y) : J → ℂ :=
  (W.repr (((Real.sqrt (1 + secondMoment p y) : ℝ) : ℂ)⁻¹ •
    payoffState p (onePlusIy y))).ofLp

variable {p y : ι → ℝ} (W : WalkSpectrum (J := J) p y)

/-- The squared Euclidean norm is the sum of the squared coordinate moduli. -/
private theorem euclidean_norm_sq {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The second moment of a nonnegative law is nonnegative. -/
private theorem second_moment_nonneg (hp : ∀ i, 0 ≤ p i) :
    0 ≤ secondMoment p y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- The starting coordinates carry a normalized Born law. -/
private theorem start_normalized [DecidableEq ι] (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    Normalized (startCoords W) := by
  change ∑ j, ‖W.repr (payoffState p oneVar) j‖ ^ 2 = 1
  rw [← euclidean_norm_sq, W.repr.norm_map, euclidean_norm_sq]
  simpa [payoffState, oneVar] using (normSq_ket p hp (oneVar : ι → ℂ)).trans
    (by simpa [oneVar] using hsum)

/-- The tilted coordinates carry a normalized Born law. -/
private theorem tilted_normalized [DecidableEq ι] (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : Normalized (tiltedCoords W) := by
  let R := Real.sqrt (1 + secondMoment p y)
  have hR : 0 < R := Real.sqrt_pos.2 (by linarith [second_moment_nonneg (y := y) hp])
  have hR2 : R ^ 2 = 1 + secondMoment p y :=
    Real.sq_sqrt (by linarith [second_moment_nonneg (y := y) hp])
  change ∑ j, ‖W.repr ((R : ℂ)⁻¹ • payoffState p (onePlusIy y)) j‖ ^ 2 = 1
  rw [← euclidean_norm_sq, W.repr.norm_map, norm_smul, mul_pow,
    euclidean_norm_sq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  change (R⁻¹) ^ 2 * (∑ i, ‖ket p (onePlusIy y) i‖ ^ 2) = 1
  rw [fact3_13_normSq p y hp hsum, ← hR2, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow]

/-- The concrete half-difference identity in the supplied orthonormal coordinates,
with the tilted state normalized. -/
private theorem filter_tilted [DecidableEq ι] (hsum : ∑ i, p i = 1) (j : J) :
    filtered W.phase (tiltedCoords W) j =
      (((Real.sqrt (1 + secondMoment p y) : ℝ) : ℂ)⁻¹ *
        (Complex.I * (mean p y : ℂ))) * startCoords W j := by
  have h := prop3_15 p y hsum
  have hv : (2 : ℂ)⁻¹ •
      (payoffState p (onePlusIy y) - payoffState p (walkU p y (onePlusIy y))) =
      (Complex.I * (mean p y : ℂ)) • payoffState p oneVar := by
    ext i
    change (2 : ℂ)⁻¹ * (ket p (onePlusIy y) i - ket p (walkU p y (onePlusIy y)) i) =
      (Complex.I * (mean p y : ℂ)) * ket p oneVar i
    rw [← congrFun h i]
    simp only [halfSub, div_eq_mul_inv, mul_comm]
  have hc := congrArg (fun v : EuclideanSpace ℂ ι => W.repr v j) hv
  simp only [map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    W.diagonalizes] at hc
  simp only [filtered, tiltedCoords, startCoords, filterCoeff, map_smul,
    PiLp.smul_apply, smul_eq_mul]
  change ((1 - phaseCoeff (W.phase j)) / 2) * (_ *
      W.repr (payoffState p (onePlusIy y)) j) = _ * W.repr (payoffState p oneVar) j
  linear_combination ((Real.sqrt (1 + secondMoment p y) : ℝ) : ℂ)⁻¹ * hc

/-- The squared modulus of the scalar relating the two filtered spectral states. -/
private theorem norm_sq_scale (hp : ∀ i, 0 ≤ p i) :
    ‖((Real.sqrt (1 + secondMoment p y) : ℝ) : ℂ)⁻¹ *
      (Complex.I * (mean p y : ℂ))‖ ^ 2 = (mean p y) ^ 2 / (1 + secondMoment p y) := by
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (by linarith [second_moment_nonneg (y := y) hp]),
    div_eq_mul_inv, mul_comm]

/-- Proposition 3.16. The haversine expectation of the normalized tilted state
is the squared mean divided by one plus the second moment. -/
theorem tilted_haversine_expectation [DecidableEq ι] (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    thetaExp (tiltedCoords W) W.phase hav = (mean p y) ^ 2 / (1 + secondMoment p y) := by
  rw [← prop3_8_forward]
  have hpoint (j : J) : ‖filtered W.phase (tiltedCoords W) j‖ ^ 2 =
      (mean p y) ^ 2 / (1 + secondMoment p y) * ‖startCoords W j‖ ^ 2 := by
    rw [filter_tilted W hsum, norm_mul, mul_pow, norm_sq_scale hp]
  simp_rw [hpoint]
  have h : ∑ j, ‖startCoords W j‖ ^ 2 = 1 := start_normalized W hp hsum
  rw [← Finset.mul_sum, h, mul_one]

/-- Proposition 3.17. The inverse haversine expectation of the starting state
is determined by the first two payoff moments when the mean and haversines are nonzero. -/
theorem start_inverse_haversine_expectation [DecidableEq ι] (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hμ : mean p y ≠ 0) (hphase : ∀ j, hav (W.phase j) ≠ 0) :
    thetaExp (startCoords W) W.phase (fun θ => (hav θ)⁻¹) =
      (1 + secondMoment p y) / (mean p y) ^ 2 := by
  let a := (mean p y) ^ 2 / (1 + secondMoment p y)
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero 2 hμ)
    (by linarith [second_moment_nonneg (y := y) hp])
  have hpoint (j : J) : juProb (startCoords W) j * (hav (W.phase j))⁻¹ =
      a⁻¹ * juProb (tiltedCoords W) j := by
    have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (filter_tilted W hsum j)
    change ‖filtered W.phase (tiltedCoords W) j‖ ^ 2 = _ at h
    rw [normSq_filtered_apply, norm_mul, mul_pow, norm_sq_scale hp] at h
    change juProb (tiltedCoords W) j * hav (W.phase j) = a * juProb (startCoords W) j at h
    field_simp [ha, hphase j]
    nlinarith [h]
  have ht : ∑ j, juProb (tiltedCoords W) j = 1 := tilted_normalized W hp hsum
  simp only [thetaExp, hpoint, ← Finset.mul_sum, ht, mul_one, a, inv_div]

/-- The inner product of amplitude functions agrees with the Euclidean inner product. -/
private theorem inner_eq_euclidean {I : Type*} [Fintype I] [DecidableEq I]
    (a b : EuclideanSpace ℂ I) : Inner a.ofLp b.ofLp = ⟪a, b⟫_ℂ := by
  rw [inner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The real part of the overlap of the starting and normalized tilted states is
the reciprocal of the tilted vector's length, in any orthonormal coordinates. -/
private theorem overlap_re [DecidableEq ι] [DecidableEq J] (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (Inner (startCoords W) (tiltedCoords W)).re = (Real.sqrt (1 + secondMoment p y))⁻¹ := by
  unfold startCoords tiltedCoords
  rw [inner_eq_euclidean (W.repr _) (W.repr _), W.repr.inner_map_map, inner_smul_right,
    ← inner_eq_euclidean (payoffState p oneVar) (payoffState p (onePlusIy y))]
  change (((Real.sqrt (1 + secondMoment p y) : ℝ) : ℂ)⁻¹ *
    Inner (ket p oneVar) (ket p (onePlusIy y))).re = _
  rw [fact3_13_inner p y hp hsum, ← Complex.ofReal_inv]
  simp [Complex.mul_re]

/-- The Markov moment in Equation (54) is at most the payoff second moment.
The walk identity relates the square roots of the two Born weights pointwise. -/
theorem start_reciprocal_height_moment [DecidableEq ι] [DecidableEq J]
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hμ : mean p y ≠ 0) (hphase : ∀ j, hav (W.phase j) ≠ 0) :
    ∑ j, juProb (startCoords W) j *
      (1 - (hOf (Real.sqrt (secondMoment p y)) (mean p y) W.phase j)⁻¹) ^ 2
      ≤ secondMoment p y := by
  let R := Real.sqrt (1 + secondMoment p y)
  have hs := second_moment_nonneg (y := y) hp
  have hR2 : R ^ 2 = 1 + secondMoment p y := Real.sq_sqrt (by linarith)
  have hR1 : 1 ≤ R := (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp (by
    rw [hR2]
    nlinarith)
  have hR : 0 < R := by linarith
  have hμpos : 0 < |mean p y| := abs_pos.mpr hμ
  have hterm (j : J) : juProb (startCoords W) j *
      (1 - (hOf (Real.sqrt (secondMoment p y)) (mean p y) W.phase j)⁻¹) ^ 2 =
      (Real.sqrt (BornProb (startCoords W) j) - Real.sqrt (BornProb (tiltedCoords W) j)) ^ 2 := by
    let H := hOf (Real.sqrt (secondMoment p y)) (mean p y) W.phase j
    have hH : H = R / |mean p y| * Real.sqrt (hav (W.phase j)) := by
      simp [H, hOf, R, Real.sq_sqrt hs]
    have hfilter : ‖filterCoeff (W.phase j)‖ = Real.sqrt (hav (W.phase j)) := by
      rw [← normSq_filterCoeff, Real.sqrt_sq (norm_nonneg _)]
    have h := congrArg norm (filter_tilted W hsum j)
    change ‖filterCoeff (W.phase j) * tiltedCoords W j‖ = _ at h
    rw [norm_mul, hfilter, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hR.le, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at h
    have heq : H * ‖tiltedCoords W j‖ = ‖startCoords W j‖ := by
      rw [hH, mul_assoc, h]
      field_simp [hμpos.ne', hR.ne']
    have hH0 : H ≠ 0 := by
      rw [hH]
      exact (mul_pos (div_pos hR hμpos) (Real.sqrt_pos.2
        (lt_of_le_of_ne (hav_nonneg _) (hphase j).symm))).ne'
    change ‖startCoords W j‖ ^ 2 * (1 - H⁻¹) ^ 2 = _
    rw [← mul_pow]
    simp only [BornProb, Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [heq.symm]
    field_simp [hH0]
  simp_rw [hterm]
  change hellingerSq (BornProb (startCoords W)) (BornProb (tiltedCoords W)) ≤ _
  have hBC := prop3_6_hellinger (startCoords W) (tiltedCoords W)
    (start_normalized W hp hsum) (tilted_normalized W hp hsum)
  have hinner := Complex.re_le_norm (Inner (startCoords W) (tiltedCoords W))
  rw [overlap_re W hp hsum] at hinner
  change R⁻¹ ≤ _ at hinner
  have hinv := inv_mul_cancel₀ hR.ne'
  have hInvLe : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (sub_nonneg.mpr hInvLe),
    sq_nonneg (R - 1)]

/-- The payoff mean has magnitude at most the root second moment. -/
private theorem abs_mean_le_root_second_moment (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : |mean p y| ≤ Real.sqrt (secondMoment p y) := by
  let μ := mean p y
  have hv : 0 ≤ ∑ i, p i * (y i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hsum_sq : ∑ i, p i * (y i - μ) ^ 2 = secondMoment p y - μ ^ 2 := by
    calc
      _ = ∑ i, (p i * y i ^ 2 - (2 * μ) * (p i * y i) + μ ^ 2 * p i) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hsum]
        change secondMoment p y - (2 * μ) * μ + μ ^ 2 * 1 = _
        ring
  rw [hsum_sq] at hv
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
    Real.sq_sqrt (second_moment_nonneg (y := y) hp)]
  linarith

/-- Theorem 3.21 for the concrete walk. For any fixed `C ≥ 1` with `C s < 1`,
the starting Born mass outside the normalized haversine interval is at most `2/C²`. -/
theorem start_height_tail [DecidableEq ι] [DecidableEq J] (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hμ : mean p y ≠ 0) (hphase : ∀ j, hav (W.phase j) ≠ 0)
    (C : ℝ) (hC : 1 ≤ C) (hCs : C * Real.sqrt (secondMoment p y) < 1) :
    let s := Real.sqrt (secondMoment p y)
    (∑ j ∈ Finset.univ.filter (fun j => ¬ hOf s (mean p y) W.phase j ∈
      Set.Icc (1 / (1 + C * s)) (1 / (1 - C * s))), juProb (startCoords W) j)
      ≤ 2 / C ^ 2 := by
  exact theorem3_21 (juProb (startCoords W)) W.phase (mean p y)
    (Real.sqrt (secondMoment p y)) C (fun _ => sq_nonneg _) hμ hC (Real.sqrt_nonneg _)
    hCs hphase ((start_reciprocal_height_moment W hp hsum hμ hphase).trans (by
      rw [Real.sq_sqrt (second_moment_nonneg (y := y) hp)]
      linarith [second_moment_nonneg (y := y) hp]))

/-- Corollary 3.23 and Theorem 3.18 at `t = 1`. For each fixed `t ≥ 1`, the
starting Born law places at least `1 - 2/(9t²)` mass in the stated principal-phase
interval when the root second moment is at most `1/(16t)`. -/
theorem start_phase_tail [DecidableEq ι] [DecidableEq J] (t : ℝ) (ht : 1 ≤ t)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hμ : mean p y ≠ 0)
    (hprincipal : ∀ j, |W.phase j| ≤ Real.pi) (hphase : ∀ j, hav (W.phase j) ≠ 0)
    (hs : Real.sqrt (secondMoment p y) ≤ 1 / (16 * t)) :
    (∑ j ∈ Finset.univ.filter (fun j =>
      ¬ ((13 / 16 : ℝ) * 2 * |mean p y| ≤ |W.phase j| ∧
        |W.phase j| ≤ (5 / 4 : ℝ) * 2 * |mean p y|)), juProb (startCoords W) j)
      ≤ 2 / (9 * t ^ 2) := by
  have h := corollary3_23 t ht (juProb (startCoords W)) W.phase (mean p y)
    (Real.sqrt (secondMoment p y)) (fun _ => sq_nonneg _) hμ (Real.sqrt_nonneg _)
    hs (abs_mean_le_root_second_moment hp hsum) hprincipal hphase
    ((start_reciprocal_height_moment W hp hsum hμ hphase).trans (by
      rw [Real.sq_sqrt (second_moment_nonneg (y := y) hp)]
      linarith [second_moment_nonneg (y := y) hp]))
  have ht' : t ≠ 0 := by linarith
  have hc : 3 * t * (1 / (16 * t)) = 3 / 16 := by field_simp
  have hd : 4 * t * (1 / (16 * t)) = 1 / 4 := by
    field_simp
    norm_num
  simpa only [hc, hd, show (1 : ℝ) - 3 / 16 = 13 / 16 by norm_num,
    show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] using h

/-- The decision step of Theorem 3.19. Given a readout coupled to the ideal
phase law with error at most `ε/6` except on mass `1/9`, thresholding the readout
magnitude at `71ε/50` misclassifies at most `1/3` of the mass. -/
theorem threshold_readout_failure_le [DecidableEq ι] [DecidableEq J]
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hμ : mean p y ≠ 0)
    (hprincipal : ∀ j, |W.phase j| ≤ Real.pi) (hphase : ∀ j, hav (W.phase j) ≠ 0)
    (hs : Real.sqrt (secondMoment p y) ≤ 1 / 16)
    {K : Type*} [Fintype K] (estimate : K → ℝ) (w : J × K → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hmarginal : ∀ j, ∑ k, w (j, k) = juProb (startCoords W) j)
    (ε : ℝ) (hε : 0 < ε) (hgap : |mean p y| ≤ ε / 2 ∨ ε ≤ |mean p y|)
    (herror : (∑ a ∈ Finset.univ.filter (fun a : J × K =>
      ε / 6 < |W.phase a.1 - estimate a.2|), w a) ≤ 1 / 9) :
    (∑ a ∈ Finset.univ.filter (fun a : J × K =>
      ¬ (|estimate a.2| ≤ (71 / 50 : ℝ) * ε ↔ |mean p y| ≤ ε / 2)), w a) ≤ 1 / 3 := by
  classical
  let good (j : J) := (13 / 16 : ℝ) * 2 * |mean p y| ≤ |W.phase j| ∧
    |W.phase j| ≤ (5 / 4 : ℝ) * 2 * |mean p y|
  let badPhase := Finset.univ.filter (fun a : J × K => ¬ good a.1)
  let badReadout := Finset.univ.filter (fun a : J × K => ε / 6 < |W.phase a.1 - estimate a.2|)
  have hphase_mass : ∑ a ∈ badPhase, w a ≤ 2 / 9 := by
    have hsum_prod : ∑ a ∈ badPhase, w a =
        ∑ j ∈ Finset.univ.filter (fun j => ¬ good j), ∑ k, w (j, k) := by
      have heq : badPhase = (Finset.univ.filter (fun j => ¬ good j)).product Finset.univ := by
        ext a
        simp [badPhase]
      rw [heq]
      exact Finset.sum_product _ _ _
    rw [hsum_prod]
    simp_rw [hmarginal]
    have h := start_phase_tail W 1 (by norm_num) hp hsum hμ hprincipal hphase (by simpa using hs)
    simpa only [one_pow, mul_one, good] using h
  have hsub : Finset.univ.filter (fun a : J × K =>
      ¬ (|estimate a.2| ≤ (71 / 50 : ℝ) * ε ↔ |mean p y| ≤ ε / 2)) ⊆
      badPhase ∪ badReadout := by
    intro a ha
    by_contra hbad
    have hg : good a.1 := by
      by_contra hh
      exact hbad (Finset.mem_union_left _ (by simp [badPhase, hh]))
    have he : |W.phase a.1 - estimate a.2| ≤ ε / 6 := by
      by_contra hh
      exact hbad (Finset.mem_union_right _ (by simp [badReadout, lt_of_not_ge hh]))
    have hdist := abs_abs_sub_abs_le_abs_sub (W.phase a.1) (estimate a.2)
    have hb := abs_le.mp (hdist.trans he)
    apply (Finset.mem_filter.mp ha).2
    rcases hgap with hsmall | hlarge
    · have hupper := hg.2
      exact iff_of_true (by linarith) hsmall
    · have hlower := hg.1
      exact iff_of_false (by linarith) (by linarith)
  calc
    _ ≤ ∑ a ∈ badPhase ∪ badReadout, w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hw a
    _ ≤ (∑ a ∈ badPhase, w a) + ∑ a ∈ badReadout, w a := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hw a)
    _ ≤ 1 / 3 := by linarith [show ∑ a ∈ badReadout, w a ≤ 1 / 9 from herror]

end Qatlib.Papers.QMonteCarlo22.MainResults.WalkPhaseConcentration
