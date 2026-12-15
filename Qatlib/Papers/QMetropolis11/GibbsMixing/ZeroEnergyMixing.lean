/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMetropolis11.AcceptanceCoin.PhaseEstimationPOVM.SourcePhaseEstimationPOVM
public import Qatlib.Concepts.Dynamics.Thermal.GibbsMetropolis.RationalBath.DiagonalMetropolisKernel
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ProductPOVM.TensorPauliTwirl
public import Qatlib.Foundations.Information.States.MixedFidelity.TraceNormRankBound

/-!
# Exact Metropolis mixing for the zero Hamiltonian

For the zero Hamiltonian, both finite-precision energy estimates in [TemmeEtAl2011] are
deterministic. The acceptance coin then accepts every proposal. An identity and Pauli mixture
gives an explicit proposal law whose induced update has an exact trace-norm mixing rate.

## References

* [Temme et al., 2011][TemmeEtAl2011]
-/

@[expose] public section
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
  (pauliWordOp_unitary pauliWordOp_herm)
open Qatlib.Concepts.ShadowModels.ProductPOVM (tensor_pauli_twirl)
open Qatlib.Concepts.GibbsMetropolis.RationalBath (thermalAcceptance)
open Qatlib.Papers.QMetropolis11.AcceptanceCoin.PhaseEstimationPOVM
open scoped BigOperators

namespace Qatlib.Papers.QMetropolis11.GibbsMixing

/-- At phase zero the finite Fourier readout returns zero with amplitude one,
at every register width. -/
theorem zeroEnergy_qpeAmplitude (r : ℕ) (x : Fin (2 ^ r)) :
    qpeAmplitude 0 r x = if x = 0 then 1 else 0 := by
  have hzero : qpeAmplitude 0 r 0 = 1 := by
    simp [qpeAmplitude, nsmul_eq_mul, Nat.cast_pow]
  split_ifs with hx
  · subst x
    exact hzero
  have hsum := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (2 ^ r))))
    (f := fun j => ‖qpeAmplitude 0 r j‖ ^ 2) (Finset.mem_univ 0)
  rw [hzero, norm_one, one_pow, source_qpe_born_normalization] at hsum
  have hr : (∑ j ∈ (Finset.univ : Finset (Fin (2 ^ r))).erase 0,
      ‖qpeAmplitude 0 r j‖ ^ 2) = 0 := by linarith
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hr x (by simp [hx])
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Coin-outcome Kraus operator after the two finite phase estimates at zero energy. The
energy decoder uses the source grid spacing `2π/t`. -/
def zeroEnergyCoinKraus {n : ℕ} (r : ℕ) (β t : ℝ) (C : Matrix (Reg n) (Reg n) ℂ)
    (accept : Bool) (z : Fin (2 ^ r) × Fin (2 ^ r)) : Matrix (Reg n) (Reg n) ℂ :=
  let e := fun x : Fin (2 ^ r) => (2 * Real.pi / t) * (x : ℝ)
  let f := thermalAcceptance e β z.1 z.2
  let w : ℝ := if accept then Real.sqrt f else Real.sqrt (1 - f)
  (qpeAmplitude 0 r z.1 * qpeAmplitude 0 r z.2 * (w : ℂ)) • C

/-- For any proposal, the sole nonzero outcome is acceptance with both estimates zero. -/
theorem zeroEnergyCoinKraus_eq {n : ℕ} (r : ℕ) (β t : ℝ) (C : Matrix (Reg n) (Reg n) ℂ)
    (accept : Bool) (z : Fin (2 ^ r) × Fin (2 ^ r)) :
    zeroEnergyCoinKraus r β t C accept z =
      if accept = true ∧ z = (0, 0) then C else 0 := by
  obtain ⟨u, v⟩ := z
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · subst u
    subst v
    cases accept <;> simp [zeroEnergyCoinKraus, zeroEnergy_qpeAmplitude, thermalAcceptance]
  · simp [zeroEnergyCoinKraus, zeroEnergy_qpeAmplitude, hv, Prod.ext_iff]
  · simp [zeroEnergyCoinKraus, zeroEnergy_qpeAmplitude, hu, Prod.ext_iff]
  · simp [zeroEnergyCoinKraus, zeroEnergy_qpeAmplitude, hu, Prod.ext_iff]

/-- Discard the two energy registers after a successful coin outcome. -/
def zeroEnergyProposalUpdate {n : ℕ} (r : ℕ) (β t : ℝ)
    (C A : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ z : Fin (2 ^ r) × Fin (2 ^ r),
    zeroEnergyCoinKraus r β t C true z * A * (zeroEnergyCoinKraus r β t C true z)ᴴ

private theorem proposalUpdate_eq {n : ℕ} (r : ℕ) (β t : ℝ)
    (C A : Matrix (Reg n) (Reg n) ℂ) : zeroEnergyProposalUpdate r β t C A = C * A * Cᴴ := by
  simp_rw [zeroEnergyProposalUpdate, zeroEnergyCoinKraus_eq, true_and]
  rw [Finset.sum_eq_single (0, 0)]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The zero-energy Metropolis update proposes identity with weight `1-p` and
a uniformly sampled Pauli word with weight `p`. -/
def zeroEnergyUpdate (n r : ℕ) (β t p : ℝ) (A : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  (1 - (p : ℂ)) • zeroEnergyProposalUpdate r β t 1 A +
    (p : ℂ) • (↑(Fintype.card (PauliWord n)) : ℂ)⁻¹ •
      ∑ w : PauliWord n, zeroEnergyProposalUpdate r β t (pauliWordOp n w) A

/-- With every proposal accepted, the uniform Pauli part replaces the state by its trace
times the zero-energy Gibbs state. -/
theorem zeroEnergyUpdate_eq (n r : ℕ) (β t p : ℝ) (A : Matrix (Reg n) (Reg n) ℂ) :
    zeroEnergyUpdate n r β t p A =
      (1 - (p : ℂ)) • A + (p : ℂ) • (A.trace / (2 : ℂ) ^ n) •
        (1 : Matrix (Reg n) (Reg n) ℂ) := by
  have hc : Fintype.card (PauliWord n) = 4 ^ n := by
    change Fintype.card (Fin n → Pauli1) = 4 ^ n
    rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Pauli1 = 4 by decide]
  simp only [zeroEnergyUpdate, proposalUpdate_eq, Matrix.conjTranspose_one, one_mul, mul_one,
    tensor_pauli_twirl, hc, Nat.cast_pow, Nat.cast_ofNat, smul_smul]
  congr 2
  rw [show (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n by rw [← mul_pow]; norm_num]
  field_simp [pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)]

private theorem zeroEnergyUpdate_trace (n r : ℕ) (β t p : ℝ)
    (A : Matrix (Reg n) (Reg n) ℂ) : (zeroEnergyUpdate n r β t p A).trace = A.trace := by
  have hc : Fintype.card (Reg n) = 2 ^ n := by
    change Fintype.card (Fin n → Bool) = 2 ^ n
    simp
  rw [zeroEnergyUpdate_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, hc]
  push_cast
  simp only [smul_eq_mul]
  field_simp [pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)]
  ring

/-- On pairs with equal trace, every update multiplies their traceless difference by
`1-p`. The trace-norm contraction factor after `K` updates is exactly `(1-p)^K`. -/
theorem zeroEnergyUpdate_traceNorm_iterate (n r : ℕ) (β t p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (K : ℕ) (A B : Matrix (Reg n) (Reg n) ℂ)
    (htr : A.trace = B.trace) :
    let T := zeroEnergyUpdate n r β t p
    ((T^[K]) A - (T^[K]) B).traceNorm = (1 - p) ^ K * (A - B).traceNorm := by
  let T := zeroEnergyUpdate n r β t p
  have hstep (X Y : Matrix (Reg n) (Reg n) ℂ) (h : X.trace = Y.trace) :
      T X - T Y = (1 - (p : ℂ)) • (X - Y) := by
    dsimp [T]
    rw [zeroEnergyUpdate_eq, zeroEnergyUpdate_eq, h, smul_sub]
    abel
  have hiter (k : ℕ) :
      ((T^[k]) A).trace = ((T^[k]) B).trace ∧
        (T^[k]) A - (T^[k]) B = (1 - (p : ℂ)) ^ k • (A - B) := by
    induction k with
    | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, one_smul]
        exact ⟨htr, trivial⟩
    | succ k ih =>
        simp only [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · simpa only [T, zeroEnergyUpdate_trace] using ih.1
        · rw [hstep _ _ ih.1, ih.2, smul_smul, pow_succ']
  change ((T^[K]) A - (T^[K]) B).traceNorm = _
  rw [(hiter K).2, Matrix.traceNorm_smul, norm_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2)]

/-- The uniform proposal case reaches the normalized identity in one update, including
for any finite phase-estimation width. -/
theorem zeroEnergyUpdate_uniform (n r : ℕ) (β t : ℝ) (A : Matrix (Reg n) (Reg n) ℂ)
    (htr : A.trace = 1) :
    zeroEnergyUpdate n r β t 1 A = ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  rw [zeroEnergyUpdate_eq, htr]
  simp [one_div]

/-- Every Pauli proposal is unitary and equals its own reverse proposal. -/
theorem zeroEnergyPauli_proposal (n : ℕ) (w : PauliWord n) :
    pauliWordOp n w ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
      (pauliWordOp n w)ᴴ = pauliWordOp n w :=
  ⟨pauliWordOp_unitary n w, pauliWordOp_herm n w⟩

/-- The zero-energy Gibbs matrix is fixed for every mixture weight. -/
theorem zeroEnergyUpdate_fixesGibbs (n r : ℕ) (β t p : ℝ) :
    let σ := ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ)
    zeroEnergyUpdate n r β t p σ = σ := by
  let σ := ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ)
  have hcard : Fintype.card (Reg n) = 2 ^ n := by
    change Fintype.card (Fin n → Bool) = 2 ^ n
    simp
  have htrace : σ.trace = 1 := by
    dsimp [σ]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, hcard,
      Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  change zeroEnergyUpdate n r β t p σ = σ
  rw [zeroEnergyUpdate_eq, htrace, one_div]
  change (1 - (p : ℂ)) • σ + (p : ℂ) • σ = σ
  rw [← add_smul, sub_add_cancel, one_smul]

/-- Positive uniform proposal weight makes the Gibbs state the unique trace-one fixed point. -/
theorem zeroEnergyUpdate_uniqueFixed (n r : ℕ) (β t p : ℝ) (hp : 0 < p)
    (A : Matrix (Reg n) (Reg n) ℂ) (htrace : A.trace = 1) :
    zeroEnergyUpdate n r β t p A = A ↔
      A = ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  let σ := ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ)
  change zeroEnergyUpdate n r β t p A = A ↔ A = σ
  constructor
  · intro hf
    rw [zeroEnergyUpdate_eq, htrace, one_div] at hf
    change (1 - (p : ℂ)) • A + (p : ℂ) • σ = A at hf
    have hz : (p : ℂ) • (A - σ) = 0 := by
      calc
        _ = A - ((1 - (p : ℂ)) • A + (p : ℂ) • σ) := by module
        _ = 0 := by rw [hf, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne'))
  · rintro rfl
    exact zeroEnergyUpdate_fixesGibbs n r β t p

end Qatlib.Papers.QMetropolis11.GibbsMixing
