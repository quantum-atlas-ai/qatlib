/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Qatlib.Concepts.Dynamics.Thermal.GibbsMetropolis.RationalBath.ApproximateRationalGibbs
public import Qatlib.Concepts.Dynamics.Thermal.GibbsMetropolis.RationalBath.DiagonalMetropolisKernel
public import Qatlib.Papers.QMetropolis11.AcceptanceCoin.PhaseEstimationPOVM.SourcePhaseEstimationPOVM

@[expose] public section

/-!
# Exact-grid Metropolis steps with permutation proposals

For a nondegenerate spectrum on the finite phase-estimation grid of
[TemmeEtAl2011] ([arXiv](https://arxiv.org/abs/0911.3635v2)), prescribed permutation proposals send each energy basis
vector to a single energy basis vector. The initial energy outcome removes
off-diagonal entries. On rejection, reversing the permutation restores the
initial energy vector with certainty, so the first recovery test succeeds.
Uniform cyclic shifts give the uniform-proposal thermal kernel. As a result,
the full measure-and-prepare update satisfies the four-index identity and
has a Gibbs minorization at each finite inverse temperature.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Papers.QMetropolis11.AcceptanceCoin.PhaseEstimationPOVM

namespace Qatlib.Papers.QMetropolis11.GibbsMixing

/-- Equation (71) gives a delta amplitude for any exactly representable energy label. -/
theorem qpeAmplitude_on_grid (r : ℕ) (j x : Fin (2 ^ r)) :
    qpeAmplitude ((j : ℝ) / (2 : ℝ) ^ r) r x = if x = j then 1 else 0 := by
  let φ : ℝ := (j : ℝ) / (2 : ℝ) ^ r
  have hj : qpeAmplitude φ r j = 1 := by
    simp [qpeAmplitude, φ, nsmul_eq_mul, Nat.cast_pow]
  split_ifs with hx
  · simpa [hx, φ] using hj
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (2 ^ r))))
    (f := fun y => ‖qpeAmplitude φ r y‖ ^ 2) (Finset.mem_univ j)
  rw [hj, norm_one, one_pow, source_qpe_born_normalization] at hs
  have hz : ∑ y ∈ (Finset.univ : Finset (Fin (2 ^ r))).erase j,
      ‖qpeAmplitude φ r y‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz x (by simp [hx])))

/-- Decoding the distinct grid labels assigns energy in units of the phase-estimation spacing. -/
def gridEnergy {D r : ℕ} (label : Fin D ↪ Fin (2 ^ r)) (spacing : ℝ) (i : Fin D) : ℝ :=
  spacing * (label i : ℝ)

/-- Positive spacing and distinct labels give a nondegenerate energy table. -/
theorem gridEnergy_injective {D r : ℕ} (label : Fin D ↪ Fin (2 ^ r))
    (spacing : ℝ) (hs : 0 < spacing) : Function.Injective (gridEnergy label spacing) := by
  intro i j hij
  apply label.injective
  apply Fin.ext
  have h : spacing * (label i : ℝ) = spacing * (label j : ℝ) := hij
  exact_mod_cast mul_left_cancel₀ hs.ne' h

/-- The evolution time maps a decoded energy back to its exact fractional grid phase. -/
theorem gridEnergy_phase {D r : ℕ} (label : Fin D ↪ Fin (2 ^ r))
    (time : ℝ) (htime : 0 < time) (i : Fin D) :
    gridEnergy label (2 * Real.pi / time) i * time / (2 * Real.pi * (2 : ℝ) ^ r) =
      (label i : ℝ) / (2 : ℝ) ^ r := by
  unfold gridEnergy
  field_simp [htime.ne', Real.pi_ne_zero]

/-- The amplitude for the two energy readouts followed by the acceptance coin, on a
permutation proposal from energy index `i` to `j`. -/
def permutationReadoutAmplitude {D r : ℕ} (label : Fin D ↪ Fin (2 ^ r))
    (spacing β : ℝ) (i j : Fin D) (x y : Fin (2 ^ r)) (accept : Bool) : ℂ :=
  qpeAmplitude ((label i : ℝ) / (2 : ℝ) ^ r) r x *
    qpeAmplitude ((label j : ℝ) / (2 : ℝ) ^ r) r y *
    (Real.sqrt (if accept then thermalAcceptance (gridEnergy label spacing) β i j
      else 1 - thermalAcceptance (gridEnergy label spacing) β i j) : ℂ)

/-- Only the two true labels occur. On that branch the Born weight is the Metropolis
acceptance probability or its complement. -/
theorem permutationReadout_born {D r : ℕ} (label : Fin D ↪ Fin (2 ^ r))
    (spacing β : ℝ) (i j : Fin D) (x y : Fin (2 ^ r)) (accept : Bool) :
    ‖permutationReadoutAmplitude label spacing β i j x y accept‖ ^ 2 =
      if x = label i ∧ y = label j then
        if accept then thermalAcceptance (gridEnergy label spacing) β i j
        else 1 - thermalAcceptance (gridEnergy label spacing) β i j
      else 0 := by
  have ha := thermalAcceptance_pos (gridEnergy label spacing) β i j
  have hb := thermalAcceptance_le_one (gridEnergy label spacing) β i j
  by_cases hx : x = label i <;> by_cases hy : y = label j <;> cases accept <;>
    simp [permutationReadoutAmplitude, qpeAmplitude_on_grid, hx, hy, Complex.norm_real,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt, ha.le, sub_nonneg.mpr hb]

/-- A permutation proposal is the identity with its input columns permuted. -/
def permutationGate {D : ℕ} (C : Equiv.Perm (Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  (1 : Matrix (Fin D) (Fin D) ℂ).submatrix (Equiv.refl _) C

/-- The proposal is unitary and sends each basis state to the proposed basis state. -/
theorem permutationGate_run {D : ℕ} (C : Equiv.Perm (Fin D)) (i : Fin D) :
    permutationGate C ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
      ApplyGate (permutationGate C) (Ket i) = Ket (C i) := by
  refine ⟨Matrix.submatrix_equiv_mem_unitary.mpr (Submonoid.one_mem _), ?_⟩
  funext k
  simp [permutationGate, ApplyGate, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket, Matrix.one_apply]

/-- For a permutation proposal the accepted basis label is the image, and the rejected basis
label after unwinding is the preimage of that same image. -/
def permutationOutput {D : ℕ} (C : Equiv.Perm (Fin D)) (i : Fin D) (accept : Bool) : Fin D :=
  if accept then C i else C.symm (C i)

/-- A rejected proposal returns the same label before the first recovery test. -/
@[simp] theorem permutationOutput_reject {D : ℕ} (C : Equiv.Perm (Fin D)) (i : Fin D) :
    permutationOutput C i false = i := C.symm_apply_apply i

/-- A fixed proposal contributes its accepted and restored branch probabilities to the output
population. A uniformly chosen cyclic shift gives a uniform proposed label for each input. -/
def cyclicProposalKernel {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (i k : Fin D) : ℝ :=
  (∑ j : Fin D, ((if j = k then thermalAcceptance E β i j else 0) +
    (if i = k then 1 - thermalAcceptance E β i j else 0))) / D

/-- The uniform labels in the kernel are realized by cyclic shift permutations. This equality
also identifies the restoration term as the rejected branch of the same proposal. -/
theorem cyclicProposalKernel_eq_shifts {D : ℕ} [NeZero D] (E : Fin D → ℝ) (β : ℝ)
    (i k : Fin D) :
    cyclicProposalKernel E β i k =
      (∑ s : Fin D, ((if permutationOutput (Equiv.addLeft s) i true = k then
        thermalAcceptance E β i (s + i) else 0) +
        (if permutationOutput (Equiv.addLeft s) i false = k then
          1 - thermalAcceptance E β i (s + i) else 0))) / D := by
  unfold cyclicProposalKernel
  congr 1
  exact (Fintype.sum_equiv (Equiv.addRight i) _ _
    (fun s => by
      simp [permutationOutput]
      rfl)).symm

/-- The transition probabilities are the Born weights of the finite readout and coin, summed
over the actual cyclic proposals and both final basis labels. -/
theorem cyclicProposalKernel_eq_readout {D r : ℕ} [NeZero D]
    (label : Fin D ↪ Fin (2 ^ r)) (spacing β : ℝ) (i k : Fin D) :
    cyclicProposalKernel (gridEnergy label spacing) β i k =
      (∑ s : Fin D, ((if permutationOutput (Equiv.addLeft s) i true = k then
        ‖permutationReadoutAmplitude label spacing β i (s + i) (label i) (label (s + i)) true‖ ^ 2
        else 0) +
        (if permutationOutput (Equiv.addLeft s) i false = k then
          ‖permutationReadoutAmplitude label spacing β i (s + i) (label i) (label (s + i)) false‖ ^ 2
          else 0))) / D := by
  simpa only [permutationReadout_born, true_and, ite_true, Bool.false_eq_true, ite_false] using
    cyclicProposalKernel_eq_shifts (gridEnergy label spacing) β i k

/-- The accepted and rejected branches sum to the thermal transition matrix. -/
theorem cyclicProposalKernel_eq_thermal {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (i k : Fin D) :
    cyclicProposalKernel E β i k = thermalKernel D E β i k := by
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  rw [cyclicProposalKernel, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
  by_cases hik : i = k
  · subst k
    simp only [ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, thermalKernel]
    rw [← Finset.sum_div, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    field_simp
    ring
  · simp [hik, thermalKernel]

/-- The energy measurement followed by the accept/restore mixture sends any input matrix to
diagonal output, with the branch transition law on its diagonal. -/
def onGridUpdate {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun j => ∑ i, (cyclicProposalKernel E β i j : ℂ) * ρ i i

/-- Equation (25) for this update follows from reversibility of the actual accept/restore
kernel. Here `Matrix.single n m 1` represents the energy-basis ket-bra. -/
theorem onGridUpdate_four_index {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ)
    (i j n m : Fin D) :
    let p := (diagonalGibbsDist D hD E β).prob
    (Real.sqrt (p n * p m) : ℂ) * onGridUpdate E β (Matrix.single n m 1) i j =
      (Real.sqrt (p i * p j) : ℂ) * onGridUpdate E β (Matrix.single j i 1) m n := by
  dsimp only
  have hs (x : Fin D) :
      Real.sqrt ((diagonalGibbsDist D hD E β).prob x * (diagonalGibbsDist D hD E β).prob x) =
        (diagonalGibbsDist D hD E β).prob x :=
    Real.sqrt_mul_self ((diagonalGibbsDist D hD E β).nonneg x)
  have off (a b x : Fin D) (hab : a ≠ b) :
      onGridUpdate E β (Matrix.single a b 1) x x = 0 := by
    have hd (k : Fin D) : Matrix.single a b (1 : ℂ) k k = 0 :=
      Matrix.single_apply_of_ne a b 1 k k fun hk => hab (hk.1.trans hk.2.symm)
    simp [onGridUpdate, hd]
  by_cases hi : i = j <;> by_cases hn : n = m
  · subst j
    subst m
    simp [onGridUpdate, Matrix.single_apply, mul_ite, cyclicProposalKernel_eq_thermal, hs,
      ← Complex.ofReal_mul]
    exact_mod_cast (diagonal_metropolis_transition_reversible D hD E β).2.1 n i
  · subst j
    rw [off n m i hn]
    simp [onGridUpdate, Ne.symm hn]
  · subst m
    rw [off j i n (Ne.symm hi)]
    simp [onGridUpdate, hi]
  · simp [onGridUpdate, hi, Ne.symm hn]

/-- The diagonal Gibbs density is fixed by the actual on-grid update. -/
theorem onGridUpdate_stationary {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    onGridUpdate E β (diagonalGibbsDensity D hD E β) = diagonalGibbsDensity D hD E β := by
  unfold onGridUpdate
  simp only [diagonalGibbsDensity_eq]
  congr 1
  funext j
  simp only [Matrix.diagonal_apply_eq, cyclicProposalKernel_eq_thermal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1
  simpa only [mul_comm] using (diagonal_metropolis_transition_reversible D hD E β).2.2.1.2.2 j

/-- The population step of the same update. -/
def onGridPopulationStep {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (v : Fin D → ℝ) (j : Fin D) : ℝ :=
  ∑ i, cyclicProposalKernel E β i j * v i

/-- The actual matrix update on real diagonal entries is exactly the population step. -/
theorem onGridUpdate_diagonal {D : ℕ} (E : Fin D → ℝ) (β : ℝ) (v : Fin D → ℝ) :
    onGridUpdate E β (Matrix.diagonal fun i => (v i : ℂ)) =
      Matrix.diagonal fun j => (onGridPopulationStep E β v j : ℂ) := by
  simp [onGridUpdate, onGridPopulationStep, Complex.ofReal_sum]

/-- The first exact energy measurement keeps only the real diagonal of a Hermitian input. -/
theorem onGridUpdate_energy_measurement {D : ℕ} (E : Fin D → ℝ) (β : ℝ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.IsHermitian) :
    onGridUpdate E β ρ =
      onGridUpdate E β (Matrix.diagonal fun i => ((ρ i i).re : ℂ)) := by
  have hd (i : Fin D) : ((ρ i i).re : ℂ) = ρ i i := by
    have hi : (starRingEnd ℂ) (ρ i i) = ρ i i := hρ.apply i i
    apply Complex.ext
    · simp
    · simpa using (Complex.conj_eq_iff_im.mp hi).symm
  simp only [onGridUpdate, Matrix.diagonal_apply_eq, hd]

/-- Gibbs minorization gives a strict total population error bound after any finite number
of updates, in trace norm for the corresponding diagonal matrices. -/
theorem onGridUpdate_mixing {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ) (β R : ℝ)
    (hβ : 0 ≤ β) (hR : 0 ≤ R) (hE : ∀ i, 0 ≤ E i ∧ E i ≤ R)
    (v : Fin D → ℝ) (hv : ∑ i, v i = 1) (t : ℕ) :
    let σ := diagonalGibbsDensity D hD E β
    let ρ := Matrix.diagonal fun i => (v i : ℂ)
    let α := Real.exp (-β * R)
    (((onGridUpdate E β)^[t]) ρ - σ).traceNorm ≤ (1 - α) ^ t * (ρ - σ).traceNorm := by
  let p := (diagonalGibbsDist D hD E β).prob
  let step := onGridPopulationStep E β
  let α := Real.exp (-β * R)
  let K := thermalKernel D E β
  have hK := diagonal_metropolis_transition_reversible D hD E β
  have hα := diagonal_metropolis_derived_minorization D hD E β R hβ hR hE
  have hs (u : Fin D → ℝ) (j : Fin D) : step u j = ∑ i, K i j * u i := by
    simp only [step, onGridPopulationStep, K, cyclicProposalKernel_eq_thermal]
  have hm (u : Fin D → ℝ) : ∑ j, step u j = ∑ i, u i := by
    simp only [hs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hK.1.2 i, one_mul]
  have he (u : Fin D → ℝ) (hu : ∑ i, u i = 1) (j : Fin D) :
      step u j - p j = ∑ i, (K i j - α * p j) * (u i - p i) := by
    have hp : ∑ i, p i = 1 := (diagonalGibbsDist D hD E β).sum_one
    have hstat : ∑ i, K i j * p i = p j := by
      simpa only [mul_comm] using hK.2.2.1.2.2 j
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hp, hs, hstat]
    ring
  have hc (u : Fin D → ℝ) (hu : ∑ i, u i = 1) :
      (∑ j, |step u j - p j|) ≤ (1 - α) * ∑ i, |u i - p i| := by
    simp_rw [he u hu]
    calc
      _ ≤ ∑ j, ∑ i, |(K i j - α * p j) * (u i - p i)| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = (1 - α) * ∑ i, |u i - p i| := by
        have hnon (i j : Fin D) : 0 ≤ K i j - α * p j := sub_nonneg.mpr (hα.2.2 i j)
        simp_rw [abs_mul, abs_of_nonneg (hnon _ _)]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hK.1.2 i, ← Finset.mul_sum,
          (diagonalGibbsDist D hD E β).sum_one, mul_one]
  have hi : ∑ j, |((step^[t]) v) j - p j| ≤ (1 - α) ^ t * ∑ j, |v j - p j| := by
    have hm' (k : ℕ) : ∑ j, ((step^[k]) v) j = 1 := by
      induction k with
      | zero => exact hv
      | succ k ih => rw [Function.iterate_succ_apply', hm, ih]
    induction t with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (hc _ (hm' k)).trans (by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα.2.1))
  have hiter (k : ℕ) :
      ((onGridUpdate E β)^[k]) (Matrix.diagonal fun i => (v i : ℂ)) =
        Matrix.diagonal fun i => (((step^[k]) v) i : ℂ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, onGridUpdate_diagonal]
  dsimp only
  rw [diagonalGibbsDensity_eq, hiter]
  simp_rw [Matrix.diagonal_sub, ← Complex.ofReal_sub, real_diagonal_traceNorm]
  exact hi

/-- After any positive number of steps, a trace-one Hermitian input has the same error
bound with its measured energy populations as the initial distribution. -/
theorem onGridUpdate_mixing_measured {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ) (β R : ℝ)
    (hβ : 0 ≤ β) (hR : 0 ≤ R) (hE : ∀ i, 0 ≤ E i ∧ E i ≤ R)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.IsHermitian) (htrace : ρ.trace = 1) (t : ℕ) :
    let σ := diagonalGibbsDensity D hD E β
    let measured := Matrix.diagonal fun i => ((ρ i i).re : ℂ)
    let α := Real.exp (-β * R)
    (((onGridUpdate E β)^[t + 1]) ρ - σ).traceNorm ≤
      (1 - α) ^ (t + 1) * (measured - σ).traceNorm := by
  let v : Fin D → ℝ := fun i => (ρ i i).re
  have hv : ∑ i, v i = 1 := by
    simpa only [v, Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re htrace
  have he : ((onGridUpdate E β)^[t + 1]) ρ =
      ((onGridUpdate E β)^[t + 1]) (Matrix.diagonal fun i => (v i : ℂ)) := by
    simp only [Function.iterate_succ_apply, v, onGridUpdate_energy_measurement E β ρ hρ]
  dsimp only
  rw [he]
  exact onGridUpdate_mixing hD E β R hβ hR hE v hv (t + 1)

/-- A stationary trace-one Hermitian input is the Gibbs density. The first update makes it
diagonal, and strict contraction of the measured populations then forces equality. -/
theorem onGridUpdate_unique_fixed {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ) (β R : ℝ)
    (hβ : 0 ≤ β) (hR : 0 ≤ R) (hE : ∀ i, 0 ≤ E i ∧ E i ≤ R)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.IsHermitian) (htrace : ρ.trace = 1)
    (hfix : onGridUpdate E β ρ = ρ) : ρ = diagonalGibbsDensity D hD E β := by
  let w : Fin D → ℝ := fun i => (ρ i i).re
  let v := onGridPopulationStep E β w
  have hd : ρ = Matrix.diagonal fun i => (v i : ℂ) :=
    hfix.symm.trans ((onGridUpdate_energy_measurement E β ρ hρ).trans
      (onGridUpdate_diagonal E β w))
  have hv : ∑ i, v i = 1 := by
    rw [hd, Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Complex.ofReal_one] at htrace
    exact Complex.ofReal_injective htrace
  have h := onGridUpdate_mixing hD E β R hβ hR hE v hv 1
  change (onGridUpdate E β (Matrix.diagonal fun i => (v i : ℂ)) -
    diagonalGibbsDensity D hD E β).traceNorm ≤ _ at h
  simp only [← hd, hfix, pow_one] at h
  let X := ρ - diagonalGibbsDensity D hD E β
  have hz : X.traceNorm = 0 := by
    rcases eq_or_lt_of_le (Matrix.traceNorm_nonneg X) with he | hp
    · exact he.symm
    have ha : 1 - Real.exp (-β * R) < 1 := sub_lt_self _ (Real.exp_pos _)
    exact False.elim ((not_lt_of_ge h) (mul_lt_of_lt_one_left hp ha))
  exact sub_eq_zero.mp ((Matrix.traceNorm_zero_iff X).mp hz)

/-- For the two finite energy readouts and their cyclic accept/restore proposals, the Gibbs
density is fixed and the actual grid update has geometric trace-norm convergence. -/
theorem cyclicGridSampling_mixes {D r : ℕ} (hD : 0 < D)
    (label : Fin D ↪ Fin (2 ^ r)) (spacing β : ℝ) (hs : 0 < spacing) (hβ : 0 ≤ β)
    (v : Fin D → ℝ) (hv : ∑ i, v i = 1) (t : ℕ) :
    let E := gridEnergy label spacing
    let σ := diagonalGibbsDensity D hD E β
    let ρ := Matrix.diagonal fun i => (v i : ℂ)
    let α := Real.exp (-β * (spacing * (2 : ℝ) ^ r))
    onGridUpdate E β σ = σ ∧
      (((onGridUpdate E β)^[t]) ρ - σ).traceNorm ≤ (1 - α) ^ t * (ρ - σ).traceNorm := by
  refine ⟨onGridUpdate_stationary hD _ _, ?_⟩
  apply onGridUpdate_mixing hD _ β _ hβ (by positivity) _ v hv t
  intro i
  refine ⟨by unfold gridEnergy; positivity, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hs.le
  exact_mod_cast (label i).isLt.le

end Qatlib.Papers.QMetropolis11.GibbsMixing
