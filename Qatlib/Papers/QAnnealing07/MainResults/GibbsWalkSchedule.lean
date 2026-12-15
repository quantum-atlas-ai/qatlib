/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAnnealing07.MainResults.WalkSpectrum
public import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.SzegedySpectral
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-!
# Reversible Gibbs walks and adjacent-temperature projections

[SommaBoixoBarnum2007], Sections III and IV, uses a reversible stochastic matrix at each
temperature and compares Gibbs amplitudes in a common register frame. This module constructs
the two stochastic frames, verifies the Gibbs fixed state, and gives a nonasymptotic squared
overlap bound for real energies in a bounded interval. The finite product of overlaps is
the probability of the branch in which every ideal rank-one projection accepts.
-/

namespace Qatlib.Papers.QAnnealing07.MainResults

open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators

variable {I : Type} [Fintype I] [Nonempty I]

/-- The partition function of a finite real energy landscape. -/
noncomputable def annealingPartition (E : I → ℝ) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-(β * E i))

/-- Boltzmann weights at inverse temperature `β`. -/
noncomputable def annealingGibbs (E : I → ℝ) (β : ℝ) (i : I) : ℝ :=
  Real.exp (-(β * E i)) / annealingPartition E β

/-- The partition function is positive for every finite nonempty landscape. -/
theorem annealing_partition_pos (E : I → ℝ) (β : ℝ) :
    0 < annealingPartition E β := by
  unfold annealingPartition
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- The Boltzmann weights are nonnegative and sum to one. -/
theorem annealing_gibbs_law (E : I → ℝ) (β : ℝ) :
    (∀ i, 0 ≤ annealingGibbs E β i) ∧ ∑ i, annealingGibbs E β i = 1 := by
  refine ⟨fun i => div_nonneg (Real.exp_nonneg _) (annealing_partition_pos E β).le, ?_⟩
  simp only [annealingGibbs, ← Finset.sum_div]
  exact div_self (annealing_partition_pos E β).ne'

/-- The stochastic frames of a reversible chain and its normalized embedded Gibbs fixed state.
This uses the coupled-register frame before applying the temperature-specific loading inverse. -/
theorem reversible_gibbs_walk [DecidableEq I] (P : I → I → ℝ) (E : I → ℝ) (β : ℝ)
    (hP : IsTransitionMatrix P) (hrev : IsReversible P (annealingGibbs E β)) :
    IsIsometry (SzegedyIsometry P) ∧ IsIsometry (SzegedyIsometryB P) ∧
      (SzegedyIsometry P)ᴴ * SzegedyIsometryB P =
        (SzegedyDiscriminant P).map Complex.ofReal ∧
      Normalized (SzegedyEmbedState P (annealingGibbs E β)) ∧
      SzegedyWalk P *ᵥ SzegedyEmbedState P (annealingGibbs E β) =
        SzegedyEmbedState P (annealingGibbs E β) := by
  exact ⟨szegedyIsometry_conjTranspose_mul P hP, szegedyIsometryB_conjTranspose_mul P hP,
    szegedy_gram_eq_discriminant P hP,
    normalized_szegedyEmbedState P hP (annealing_gibbs_law E β).1 (annealing_gibbs_law E β).2,
    szegedyWalk_fixes_stationary P hP hrev⟩

/-- The fixed Gibbs vector in the common source register, with the second register at `zero`. -/
noncomputable def annealingReference [DecidableEq I] (E : I → ℝ) (β : ℝ) (zero : I) :
    QState (I × I) :=
  fun ij => if ij.2 = zero then (Real.sqrt (annealingGibbs E β ij.1) : ℂ) else 0

/-- Uncomputing a loading unitary that extends the stochastic frame gives the Gibbs fixed
vector in the common register, as required when composing distinct temperatures. -/
theorem annealing_uncomputed_walk_fixes_reference [DecidableEq I]
    (P : I → I → ℝ) (E : I → ℝ) (β : ℝ) (zero : I)
    (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1)
    (hload : ∀ ij x, U ij (x, zero) = SzegedyIsometry P ij x)
    (hP : IsTransitionMatrix P) (hrev : IsReversible P (annealingGibbs E β)) :
    (Uᴴ * SzegedyWalk P * U) *ᵥ annealingReference E β zero =
      annealingReference E β zero := by
  have hpush : U *ᵥ annealingReference E β zero =
      SzegedyEmbedState P (annealingGibbs E β) := by
    funext ij
    simp only [annealingReference, SzegedyEmbedState, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hload]
  rw [← Matrix.mulVec_mulVec, hpush, ← Matrix.mulVec_mulVec,
    (reversible_gibbs_walk P E β hP hrev).2.2.2.2, ← hpush, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- The real inner product of two coherent Gibbs states in the common register. -/
noncomputable def annealingOverlap (E : I → ℝ) (β β' : ℝ) : ℝ :=
  ∑ i, Real.sqrt (annealingGibbs E β i) * Real.sqrt (annealingGibbs E β' i)

omit [Nonempty I] in
/-- The overlap is the actual inner product of Gibbs amplitudes in the common register. -/
theorem annealing_reference_inner [DecidableEq I]
    (E : I → ℝ) (β β' : ℝ) (zero : I) :
    Inner (annealingReference E β zero) (annealingReference E β' zero) =
      (annealingOverlap E β β' : ℂ) := by
  rw [inner_apply, annealingOverlap, Complex.ofReal_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single zero]
  · simp [annealingReference, Complex.ofReal_mul]
  · intro j _ h
    simp [annealingReference, h]
  · simp

/-- The reference vector has unit norm at every temperature. -/
theorem annealing_reference_normalized [DecidableEq I] (E : I → ℝ) (β : ℝ) (zero : I) :
    Normalized (annealingReference E β zero) := by
  rw [normalized_iff_inner_self, annealing_reference_inner]
  have h : annealingOverlap E β β = 1 := by
    unfold annealingOverlap
    rw [← (annealing_gibbs_law E β).2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← sq, Real.sq_sqrt ((annealing_gibbs_law E β).1 i)]
  rw [h, Complex.ofReal_one]

omit [Nonempty I] in
/-- A nonnegative variable in `[a,1]` has second moment at most `(1+a)μ-a`. -/
private theorem tilt_second_moment (w f : I → ℝ) (a : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hlo : ∀ i, a ≤ f i) (hhi : ∀ i, f i ≤ 1) :
    (∑ i, w i * (f i) ^ 2) ≤ (1 + a) * (∑ i, w i * f i) - a := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left
      (show (f i)^2 ≤ (1+a)*f i-a by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hlo i)) (sub_nonneg.mpr (hhi i))]) (hw i))
  have hsum : (∑ i, w i * ((1 + a) * f i - a)) =
      (1 + a) * (∑ i, w i * f i) - a := by
    calc
      _ = ∑ i, ((1 + a) * (w i * f i) - a * w i) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one]
  exact h.trans_eq hsum

/-- A cooling step of size `δ ≥ 0` over energies in `[0,R]` loses at most
`(δR/2)^2` squared Gibbs overlap. The estimate uses the exact exponential tilt and holds for
every initial inverse temperature. -/
theorem annealing_overlap_sq_lower (E : I → ℝ) (β δ R : ℝ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hE : ∀ i, 0 ≤ E i ∧ E i ≤ R) :
    1 - (δ * R / 2)^2 ≤ (annealingOverlap E β (β + δ))^2 := by
  let w := annealingGibbs E β
  let f := fun i => Real.exp (-(δ * E i / 2))
  let a := Real.exp (-(δ * R / 2))
  let D := annealingPartition E (β + δ) / annealingPartition E β
  let μ := ∑ i, w i * f i
  have ha : 0 < a := Real.exp_pos _
  have hD : 0 < D := div_pos (annealing_partition_pos E _) (annealing_partition_pos E _)
  have htilt (i : I) : Real.exp (-((β + δ) * E i)) =
      Real.exp (-(β * E i)) * (f i)^2 := by
    rw [show (f i)^2 = Real.exp (-(δ * E i)) by
      dsimp [f]; rw [pow_two, ← Real.exp_add]; congr 1; ring, ← Real.exp_add]
    congr 1
    ring
  have hmoment : (∑ i, w i * (f i)^2) = D := by
    calc
      _ = ∑ i, Real.exp (-((β + δ) * E i)) / annealingPartition E β :=
        Finset.sum_congr rfl fun i _ => by rw [htilt]; dsimp [w, annealingGibbs]; ring
      _ = D := by rw [← Finset.sum_div]; rfl
  have hopen : annealingOverlap E β (β + δ) = μ / Real.sqrt D := by
    unfold annealingOverlap
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hw := (annealing_gibbs_law E β).1 i
    have hweight : annealingGibbs E (β + δ) i = w i * (f i)^2 / D := by
      dsimp [annealingGibbs, w, D]
      rw [htilt]
      field_simp [(annealing_partition_pos E β).ne', (annealing_partition_pos E (β+δ)).ne']
    rw [hweight, Real.sqrt_div (by positivity), Real.sqrt_mul hw,
      Real.sqrt_sq (Real.exp_nonneg _)]
    change Real.sqrt (w i) * (Real.sqrt (w i) * f i / Real.sqrt D) = _
    rw [← mul_div_assoc, ← mul_assoc, ← sq, Real.sq_sqrt hw]
  have hlo (i : I) : a ≤ f i := Real.exp_le_exp.mpr
    (show -(δ * R / 2) ≤ -(δ * E i / 2) by
      nlinarith [mul_le_mul_of_nonneg_left (hE i).2 hδ])
  have hhi (i : I) : f i ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (mul_nonneg hδ (hE i).1) (by norm_num)))
  have hmon := tilt_second_moment w f a (annealing_gibbs_law E β).1
    (annealing_gibbs_law E β).2 hlo hhi
  rw [hmoment] at hmon
  have hkant : 4 * a * D ≤ ((1 + a) * μ)^2 := by
    change D ≤ (1 + a) * μ - a at hmon
    nlinarith [sq_nonneg ((1 + a) * μ - 2*a),
      mul_le_mul_of_nonneg_left hmon (show 0 ≤ 4*a by positivity)]
  have hratio : 4*a / (1+a)^2 ≤ μ^2 / D := by
    apply (div_le_div_iff₀ (by positivity : 0 < (1+a)^2) hD).2
    nlinarith only [hkant]
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (mul_nonneg hδ hR) (by norm_num)))
  have hdiff : 0 ≤ 1-a ∧ 1-a ≤ δ*R/2 := by
    refine ⟨sub_nonneg.mpr ha1, ?_⟩
    dsimp [a]
    linarith [Real.add_one_le_exp (-(δ*R/2))]
  have hsmall : 1 - (δ*R/2)^2 ≤ 4*a / (1+a)^2 := by
    have hfrac : (1 - a) / (1+a) ≤ δ*R/2 := by
      apply (div_le_iff₀ (by positivity : 0 < 1+a)).2
      nlinarith [hdiff.2, mul_nonneg (show 0 ≤ δ*R/2 by positivity) ha.le]
    have hsq := pow_le_pow_left₀ (div_nonneg hdiff.1 (by positivity : 0 ≤ 1+a)) hfrac 2
    have hid : 4*a / (1+a)^2 = 1 - ((1-a)/(1+a))^2 := by
      field_simp [show 1+a ≠ 0 by positivity]
      ring
    linarith
  rw [hopen, show (μ / Real.sqrt D)^2 = μ^2 / D by rw [div_pow, Real.sq_sqrt hD.le]]
  exact hsmall.trans hratio

/-- The probability of passing every ideal Gibbs projection along the equally spaced
schedule. Each accepted projection prepares its normalized target for the following step. -/
noncomputable def idealGibbsPass (E : I → ℝ) (β δ : ℝ) (steps : ℕ) : ℝ :=
  ∏ j ∈ Finset.range steps,
    (annealingOverlap E (β + (j : ℝ)*δ) (β + (j : ℝ)*δ + δ))^2

/-- The ideal projection schedule has failure probability at most
`steps * (δR/2)^2` when the step size keeps the one-step lower bound nonnegative. -/
theorem ideal_gibbs_pass_lower (E : I → ℝ) (β δ R : ℝ) (steps : ℕ) (hδ : 0 ≤ δ)
    (hR : 0 ≤ R) (hE : ∀ i, 0 ≤ E i ∧ E i ≤ R) (hstep : (δ*R/2)^2 ≤ 1) :
    1 - (steps : ℝ) * (δ*R/2)^2 ≤ idealGibbsPass E β δ steps := by
  have hprod : (1 - (δ*R/2)^2)^steps ≤ idealGibbsPass E β δ steps := by
    unfold idealGibbsPass
    have h := Finset.prod_le_prod₀ (s := Finset.range steps)
      (f := fun _ => 1 - (δ*R/2)^2)
      (g := fun j : ℕ => (annealingOverlap E (β + (j : ℝ)*δ) (β + (j : ℝ)*δ + δ))^2)
      (fun _ _ => sub_nonneg.mpr hstep) fun j _ =>
        annealing_overlap_sq_lower E (β + (j : ℝ)*δ) δ R hδ hR hE
    simpa only [Finset.prod_const, Finset.card_range] using h
  have hbern := one_add_mul_le_pow (a := -((δ*R/2)^2)) (by linarith) steps
  exact (by simpa only [sub_eq_add_neg, mul_neg] using hbern :
    1 - (steps : ℝ) * (δ*R/2)^2 ≤ (1 - (δ*R/2)^2)^steps).trans hprod

/-- The subnormalized state on the branch accepting each rank-one projection. The operation
`ψ ↦ ⟨target, ψ⟩ • target` is the orthogonal projection onto the normalized Gibbs target. -/
noncomputable def idealGibbsBranch [DecidableEq I] (E : I → ℝ) (β δ : ℝ) (zero : I) :
    ℕ → QState (I × I)
  | 0 => annealingReference E β zero
  | j + 1 =>
      let target := annealingReference E (β + ((j + 1 : ℕ) : ℝ) * δ) zero
      Inner target (idealGibbsBranch E β δ zero j) • target

omit [Nonempty I] in
/-- The ideal accepting branch accumulates the product of the adjacent amplitudes. -/
theorem ideal_gibbs_branch_state [DecidableEq I] (E : I → ℝ) (β δ : ℝ) (zero : I) (steps : ℕ) :
    idealGibbsBranch E β δ zero steps =
      ((∏ j ∈ Finset.range steps,
        annealingOverlap E (β + (j : ℝ)*δ) (β + (j : ℝ)*δ + δ) : ℝ) : ℂ) •
          annealingReference E (β + (steps : ℝ)*δ) zero := by
  induction steps with
  | zero => simp [idealGibbsBranch]
  | succ j ih =>
    simp only [idealGibbsBranch, ih, Finset.prod_range_succ, Complex.ofReal_mul]
    rw [Qatlib.Concepts.AmplitudeCore.InvFreePhase.inner_smul_right,
      annealing_reference_inner]
    have hstep : β + (↑(j + 1) : ℝ) * δ = β + (j : ℝ)*δ + δ := by push_cast; ring
    rw [hstep]
    have hsym (u v : ℝ) : annealingOverlap E u v = annealingOverlap E v u := by
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsym (β + (j : ℝ)*δ + δ) (β + (j : ℝ)*δ)]

/-- The total Born weight of the actual ideal accepting branch is the product of squared
overlaps and satisfies the finite schedule's lower bound. -/
theorem ideal_gibbs_branch_guarantee [DecidableEq I] (E : I → ℝ)
    (β δ R : ℝ) (zero : I) (steps : ℕ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hE : ∀ i, 0 ≤ E i ∧ E i ≤ R) (hstep : (δ*R/2)^2 ≤ 1) :
    let mass := ∑ i, BornProb (idealGibbsBranch E β δ zero steps) i
    mass = idealGibbsPass E β δ steps ∧ 1 - (steps : ℝ)*(δ*R/2)^2 ≤ mass := by
  have hn := annealing_reference_normalized E (β + (steps : ℝ)*δ) zero
  unfold Normalized at hn
  have hmass : (∑ i, BornProb (idealGibbsBranch E β δ zero steps) i) =
      idealGibbsPass E β δ steps := by
    rw [ideal_gibbs_branch_state]
    simp only [BornProb, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
      hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, idealGibbsPass, Finset.prod_pow]
  exact ⟨hmass, hmass.symm ▸ ideal_gibbs_pass_lower E β δ R steps hδ hR hE hstep⟩

end Qatlib.Papers.QAnnealing07.MainResults
