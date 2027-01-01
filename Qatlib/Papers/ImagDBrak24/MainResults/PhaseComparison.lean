/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.PhaseEstimation
public import Qatlib.Papers.ImagDBrak24.MainResults.ExecutedCooling

@[expose] public section

/-!
# Ground-state weight in the phase-estimation comparison

Section V C.a of [GluzaEtAl2024ImagDBrak] (arXiv:2412.04554v2, p. 34)
compares the recursive algorithm with ideal phase estimation.
The precision register starts in
a uniform superposition. Controlled powers are followed by the inverse
Fourier transform. For a fixed unit eigenvector of phase zero we project
the data register onto that vector before summing the selected labels.

The joint mass refers to an ideal phase-estimation run. It does not
assume exact grid phases for excited states or estimate errors of a
particular Hamiltonian simulation.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.PhaseComparison

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- Ideal phase estimation with an M-dimensional precision register. -/
def output (M : ℕ) (U : Matrix ι ι ℂ) (ψ : QState ι) : QState (Fin M × ι) :=
  ApplyGate (TensorGate (QFTMatrix M)ᴴ (1 : Matrix ι ι ℂ))
    (ApplyGate (ControlledPowers U M) (TensorState (PhaseState M 0) ψ))

/-- Joint weight for precision labels in S and a successful rank-one
test of the data register against the unit vector g. -/
def joint (g : QState ι) (S : Finset (Fin M)) (v : QState (Fin M × ι)) : ℝ :=
  MeasureProb (ApplyGate (TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (pureState g)) v)
    (S ×ˢ Finset.univ)

/-- The controlled powers and final inverse Fourier transform preserve norm. -/
theorem output_normalized (hM : 0 < M) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : QState ι} (hψ : Normalized ψ) :
    Normalized (output M U ψ) := by
  have hf : (QFTMatrix M)ᴴ ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (qftMatrix_unitary hM))
  exact normalized_applyGate (tensorGate_unitary hf (one_mem _))
    (normalized_applyGate (controlledPowers_unitary U hU)
      (normalized_tensorState (phaseState_normalized hM 0) hψ))

private theorem projected_power {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {g : QState ι} (hg : U *ᵥ g = g) (k : ℕ) : pureState g * U^k = pureState g := by
  have hP : U * pureState g = pureState g := by
    ext i j
    simp only [Matrix.mul_apply, pureState]
    conv_rhs =>
      lhs
      rw [← hg]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have ha : Uᴴ * pureState g = pureState g := by
    have hu : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    calc
      _ = Uᴴ * (U * pureState g) := by rw [hP]
      _ = _ := by rw [← mul_assoc, hu, one_mul]
  have hb := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul, conjTranspose_conjTranspose, (pureState_isHermitian g).eq] at hb
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, hb]

private theorem project_controlled (M : ℕ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {g : QState ι} (hg : U *ᵥ g = g) :
    TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (pureState g) * ControlledPowers U M =
      TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (pureState g) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [tensorGate_apply, Matrix.one_apply, ControlledPowers, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst y
      simpa [Matrix.mul_apply] using congrArg (fun A : Matrix ι ι ℂ => A i j)
        (projected_power hU hg x.val)
    · simp [h]
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

/-- Only the zero precision label remains after projection onto a fixed
eigenvector of U. Its data amplitude is the initial projection. -/
theorem projected_output (hM : 0 < M) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {g : QState ι} (hg : U *ᵥ g = g) (ψ : QState ι) :
    ApplyGate (TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (pureState g)) (output M U ψ) =
      TensorState (Ket (⟨0, hM⟩ : Fin M)) (vdot g ψ • g) := by
  have commute : TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (pureState g) *
      TensorGate (QFTMatrix M)ᴴ (1 : Matrix ι ι ℂ) =
      TensorGate (QFTMatrix M)ᴴ (1 : Matrix ι ι ℂ) *
        TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (pureState g) := by
    rw [tensorGate_mul, tensorGate_mul, one_mul, one_mul, mul_one, mul_one]
  have hz : ApplyGate (QFTMatrix M)ᴴ (PhaseState M 0) = Ket (⟨0, hM⟩ : Fin M) :=
    qftMatrix_conjTranspose_mulVec_phaseState hM ⟨0, hM⟩
  rw [output, ← applyGate_mul, commute, applyGate_mul, ← applyGate_mul (TensorGate 1 _),
    project_controlled M hU hg, applyGate_tensorGate, applyGate_one, applyGate_tensorGate,
    applyGate_one, hz]
  exact congrArg _ (pureState_mulVec g ψ)

/-- For every accepted set, the joint success probability is the full
initial fidelity if zero is accepted, and zero otherwise. -/
theorem joint_eq (hM : 0 < M) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {g : QState ι} (hn : Normalized g) (hg : U *ᵥ g = g) (ψ : QState ι) (S : Finset (Fin M)) :
    joint g S (output M U ψ) = if (⟨0, hM⟩ : Fin M) ∈ S then fidelity g ψ else 0 := by
  have he : MeasureProb (vdot g ψ • g) Finset.univ = fidelity g ψ := by
    simp only [MeasureProb, BornProb, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, show ∑ i, ‖g i‖^2 = 1 from hn, mul_one, fidelity,
      Complex.normSq_eq_norm_sq]
  rw [joint, projected_output hM hU hg, measureProb_tensorState_prod, he]
  simp [MeasureProb, bornProb_ket]

/-- The ideal comparison bound for a state and a specified exact ground
eigenvector. The event includes both the precision criterion and the
ground projection. The estimate is unconditional. -/
theorem joint_le_initial (hM : 0 < M) {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {g ψ : QState ι}
    (hn : Normalized g) (hg : U *ᵥ g = g) (hψ : Normalized ψ) (S : Finset (Fin M)) :
    Normalized (output M U ψ) ∧ joint g S (output M U ψ) ≤ fidelity g ψ := by
  refine ⟨output_normalized hM hU hψ, ?_⟩
  rw [joint_eq hM hU hn hg]
  split
  · exact le_rfl
  · exact Complex.normSq_nonneg _

/-- Ideal phase estimation of the spectral Hamiltonian after rescaling.
The target coordinate has energy zero. Other phases may be off grid. -/
theorem spectral_success (hM : 0 < M) (lam : ι → ℝ) (z : ι) (hz : lam z = 0)
    {ψ : QState ι} (hψ : IsState ψ) (S : Finset (Fin M)) :
    let U := unitaryEvolve (diagHam lam) (2 * Real.pi)
    Normalized (output M U ψ) ∧ joint (basisVec z) S (output M U ψ) ≤
      fidelity (basisVec z) ψ := by
  intro U
  have hg : U *ᵥ basisVec z = basisVec z := by
    funext i
    rw [show U = unitaryEvolve (diagHam lam) (2 * Real.pi) from rfl,
      diagonal_unitary_evolve_mul_vec]
    by_cases h : i = z
    · simp [h, hz]
    · simp [basisVec, h]
  exact joint_le_initial hM (unitaryEvolve_unitary (diagHam_hermitian lam) _)
    ((isState_iff_normalized _).mp (normSq_basisVec _)) hg ((isState_iff_normalized _).mp hψ) S

/-- For a positive denominator, the open upper endpoint requires a
strict inequality before applying the affine rescaling. -/
theorem below_one_iff {E₀ Λ level : ℝ} (h : E₀ < Λ) :
    (level - E₀) / (Λ - E₀) < 1 ↔ level < Λ := by
  rw [div_lt_one (sub_pos.mpr h), sub_lt_sub_iff_right]

open scoped Matrix.Norms.L2Operator

private theorem plus_fidelity : fidelity (basisVec false) Plus = 1 / 2 := by
  rw [fidelity_basisVec, weight, Plus, hadamard_apply_false, Complex.normSq_eq_norm_sq,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (by norm_num), one_div]

/-- When the top level equals the spectral norm, the printed affine
rescaling can alias it to the ground phase. At every positive precision,
the whole input then gives label zero, although the exact ground weight
on that label is only half. -/
theorem endpoint_alias (hM : 0 < M) :
    let H : Bool → ℝ := fun i => if i then 1 else 0
    let lam := fun i => (H i - H false) / (‖diagHam H‖ - H false)
    let U := unitaryEvolve (diagHam lam) (2 * Real.pi)
    let z : Fin M := ⟨0, hM⟩
    ‖diagHam H‖ = 1 ∧ lam false = 0 ∧ lam true = 1 ∧
      U *ᵥ Plus = Plus ∧
      MeasureProb (output M U Plus) ({z} ×ˢ Finset.univ) = 1 ∧
      joint (basisVec false) {z} (output M U Plus) = 1 / 2 := by
  intro H lam U z
  have hn : ‖diagHam H‖ = 1 := by
    rw [diagHam, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      cases i <;> norm_num [H]
    · simpa [H] using norm_le_pi_norm (fun i => (H i : ℂ)) true
  have h0 : lam false = 0 := by simp [lam]
  have h1 : lam true = 1 := by simp [lam, hn, H]
  have hu (ψ : QState Bool) : U *ᵥ ψ = ψ := by
    funext i
    unfold U
    rw [diagonal_unitary_evolve_mul_vec]
    cases i <;> simp [h0, h1]
  refine ⟨hn, h0, h1, hu _, ?_, ?_⟩
  · have hev : U *ᵥ Plus = (primRoot M ^ (z.val : ℤ)) • Plus := by simp [hu, z]
    have heq : PhaseState M 0 = fun _ : Fin M => (Real.sqrt (M : ℝ) : ℂ)⁻¹ := by
      funext i
      simp [phaseState_apply]
    rw [output, heq]
    exact (qpe_exact_readout hM normalized_plus z hev).2
  · rw [joint_eq hM (unitaryEvolve_unitary (diagHam_hermitian lam) _)
      ((isState_iff_normalized _).mp (normSq_basisVec _)) (hu _) Plus]
    simp [z, plus_fidelity]

private theorem first_label (U : Matrix ι ι ℂ) (ψ : QState ι) (i : ι) :
    output 2 U ψ (0, i) = (ψ i + (U *ᵥ ψ) i) / 2 := by
  let c := (Real.sqrt 2 : ℂ)⁻¹
  let w := ApplyGate (ControlledPowers U 2) (TensorState (PhaseState 2 0) ψ)
  have hw (x : Fin 2) :
      w (x, i) = c * ((U ^ x.val) *ᵥ ψ) i := by
    simp only [w, ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ControlledPowers, Matrix.of_apply, tensorState_apply]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, phaseState_apply, Nat.cast_zero, zero_mul, zpow_zero, mul_one,
        Nat.cast_ofNat, c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  have hx (x : Fin 2) : (QFTMatrix 2)ᴴ 0 x = c := by
    simp [conjTranspose_apply, qftMatrix_apply, c]
  have hh : c * c = (2 : ℂ)⁻¹ := by
    simpa [c] using inv_sqrt_mul_inv_sqrt (show 0 < 2 by norm_num)
  change (TensorGate (QFTMatrix 2)ᴴ (1 : Matrix ι ι ℂ) *ᵥ w) (0, i) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [tensorGate_apply, hx, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.sum_univ_two, hw,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mulVec, ← mul_assoc, hh]
  ring

/-- Even with phases strictly below one, finite precision allows leakage
into the zero label. The energies −2 and −1 rescale to 0 and 1/4.
At one precision qubit the zero-label probability is 3/4, of which
exactly 1/2 is joint mass with the ground state. -/
theorem off_grid_zero :
    let H : Bool → ℝ := fun i => if i then -1 else -2
    let lam := fun i => (H i - H false) / (‖diagHam H‖ - H false)
    let U := unitaryEvolve (diagHam lam) (2 * Real.pi)
    let v := output 2 U Plus
    ‖diagHam H‖ = 2 ∧ lam false = 0 ∧ lam true = 1 / 4 ∧
      (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) ∧ Normalized v ∧
      MeasureProb v ({0} ×ˢ Finset.univ) = 3 / 4 ∧
      joint (basisVec false) {0} v = 1 / 2 ∧ fidelity (basisVec false) Plus = 1 / 2 := by
  intro H lam U v
  have hn : ‖diagHam H‖ = 2 := by
    rw [diagHam, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      cases i <;> norm_num [H]
    · simpa [H] using norm_le_pi_norm (fun i => (H i : ℂ)) false
  have h0 : lam false = 0 := by simp [lam]
  have h1 : lam true = 1 / 4 := by norm_num [lam, hn, H]
  have hu : U ∈ Matrix.unitaryGroup Bool ℂ := unitaryEvolve_unitary (diagHam_hermitian lam) _
  have hg : U *ᵥ basisVec false = basisVec false := by
    funext i
    unfold U
    rw [diagonal_unitary_evolve_mul_vec]
    cases i <;> simp [h0, basisVec]
  refine ⟨hn, h0, h1, ?_, output_normalized (by decide) hu normalized_plus, ?_, ?_,
    plus_fidelity⟩
  · intro i
    cases i <;> norm_num [Set.mem_Ico, h0, h1]
  · have hf : v (0, false) = Plus false := by
      rw [show v = output 2 U Plus from rfl, first_label]
      unfold U
      rw [diagonal_unitary_evolve_mul_vec, h0]
      simp
    have ht : v (0, true) = ((1 + Complex.I) / 2) * Plus true := by
      rw [show v = output 2 U Plus from rfl, first_label]
      unfold U
      rw [diagonal_unitary_evolve_mul_vec, h1]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * (Complex.I * (1 / 4)) =
        Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
      ring
    have hp (i : Bool) : ‖Plus i‖ ^ 2 = 1 / 2 := by
      rw [Plus, hadamard_apply_false, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        inv_pow, sq_abs, Real.sq_sqrt (by norm_num), one_div]
    have hi : ‖(1 + Complex.I) / 2‖ ^ 2 = (1 : ℝ) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    simp only [MeasureProb, Finset.sum_product, Finset.sum_singleton, Fintype.sum_bool,
      BornProb, hf, ht, norm_mul, mul_pow, hi, hp]
    norm_num
  · rw [show v = output 2 U Plus from rfl, joint_eq (by decide) hu
      ((isState_iff_normalized _).mp (normSq_basisVec _)) hg]
    simp [plus_fidelity]

end Qatlib.Papers.ImagDBrak24.MainResults.PhaseComparison
