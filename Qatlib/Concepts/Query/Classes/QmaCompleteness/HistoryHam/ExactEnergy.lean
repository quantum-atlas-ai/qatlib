/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.QmaCompleteness.HistoryHam.QmaCompletenessEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exact Feynman–Kitaev history energy

For a legal finite gate word, the uniform history of a legal input has energy equal to
its rejection probability divided by the clock length. In the soundness direction, a bound
on acceptance for legal normalized inputs implies a variational lower bound on the entire
abstract clock and work space. The proof controls the distance from each slice to the exact
evolution of the legal part of the initial slice.

The propagation term and normalized history use the abstract clock of
[KempeKitaevRegev2006], Eq. (2) and Lemma 2. The bounds here use the fixed input and output
penalties of the finite circuit model.
-/

@[expose] public section

namespace Qatlib.Concepts.QmaCompleteness.HistoryHam

open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators Classical

set_option autoImplicit false

local notation "Inner" => Qatlib.Foundations.PureStateMath.Inner

/-- The coordinate Euclidean norm is the norm of the corresponding Euclidean-space vector. -/
theorem norm_toLp {ι : Type*} [Fintype ι] (v : QState ι) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = nm v :=
  EuclideanSpace.norm_eq _

/-- The coordinate Euclidean norm satisfies the triangle inequality. -/
private theorem nm_add_le {ι : Type*} [Fintype ι] (a b : QState ι) :
    nm (a + b) ≤ nm a + nm b := by
  simpa only [← WithLp.toLp_add, norm_toLp] using
    (norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b))

/-- Multiplication by a unitary preserves the squared coordinate norm. -/
private theorem unitary_preserves_vn {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : QState ι) : vn (U *ᵥ v) = vn v := by
  simpa only [vn, Complex.normSq_eq_norm_sq] using sum_normSq_mulVec_of_mem_unitaryGroup hU v

/-- Multiplication by a unitary preserves the coordinate norm. -/
private theorem unitary_preserves_nm {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : QState ι) : nm (U *ᵥ v) = nm v := by
  rw [nm, unitary_preserves_vn hU, ← nm]

/-- The clock slices partition the squared norm of a normalized joint state. -/
theorem clock_slice_mass {n m : ℕ} {η : QState (Fin (m + 1) × Reg n)} (hη : Normalized η) :
    ∑ t : Fin (m + 1), vn (sl η t) = 1 := by
  simpa only [Normalized, Fintype.sum_prod_type, vn, sl] using hη

/-- A clock matrix unit pairs its row slice with the gate applied to its column slice. -/
private theorem clock_block_inner {n m : ℕ} (η : QState (Fin (m + 1) × Reg n))
    (s t : Fin (m + 1)) (A : Matrix (Reg n) (Reg n) ℂ) :
    Inner η (TensorGate (qmaClockTerm m s t) A *ᵥ η) = Inner (sl η s) (A *ᵥ sl η t) := by
  have hmul (k : Fin (m + 1)) (y : Reg n) :
      (TensorGate (qmaClockTerm m s t) A *ᵥ η) (k, y) =
        if k = s then (A *ᵥ sl η t) y else 0 := by
    by_cases hk : k = s <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply,
        qmaClockTerm, ket_apply', hk, ite_mul, sl]
  simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fintype.sum_prod_type, hmul,
    mul_ite, sl]

/-- The real part of a conjugate product gives the squared amplitude. -/
private theorem star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  change ((starRingEnd ℂ z) * z).re = _
  rw [starRingEnd_mul_self, Complex.ofReal_re]

/-- A diagonal bit test on one clock slice counts the mass passing that test. -/
private theorem slice_test_energy {n m : ℕ} (η : QState (Fin (m + 1) × Reg n))
    (t : Fin (m + 1)) (select : Reg n → Bool) :
    qmaEnergy (TensorGate (qmaClockTerm m t t)
      (Matrix.diagonal fun y => if select y then (1 : ℂ) else 0)) η =
      ∑ y, if select y then ‖sl η t y‖ ^ 2 else 0 := by
  rw [qmaEnergy, clock_block_inner]
  simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
    Matrix.mulVec_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs
  · rw [one_mul, star_mul_self_re]
  · simp

/-- The coordinate inner product of a vector with itself is its squared norm. -/
private theorem inner_self_re_vn {ι : Type*} [Fintype ι] (a : QState ι) :
    (Inner a a).re = vn a := by
  simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
    vn, Complex.re_sum, star_mul_self_re]

/-- Moving a matrix across the coordinate inner product conjugates the cross term. -/
private theorem adjoint_inner_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (a b : QState ι) :
    (Inner b (Aᴴ *ᵥ a)).re = (Inner a (A *ᵥ b)).re := by
  simp only [Qatlib.Foundations.PureStateMath.Inner]
  rw [star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    ← dotProduct_mulVec]
  exact Complex.conj_re _

/-- The propagation edge energy pairs its adjacent slices through the gate and its adjoint. -/
private theorem propagation_energy_cross {n m : ℕ} (U : Fin m → Matrix (Reg n) (Reg n) ℂ)
    (i : Fin m) (η : QState (Fin (m + 1) × Reg n)) :
    qmaEnergy (qmaPropTerm n m U i) η =
      (vn (sl η i.succ) + vn (sl η i.castSucc)) / 2 -
        (Inner (sl η i.succ) (U i *ᵥ sl η i.castSucc)).re := by
  simp only [qmaEnergy, qmaPropTerm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec]
  simp only [Qatlib.Foundations.PureStateMath.Inner, dotProduct_smul, dotProduct_sub,
    dotProduct_add, smul_eq_mul]
  change ((1 / 2 : ℂ) *
    (Inner η (TensorGate (qmaClockTerm m i.succ i.succ) 1 *ᵥ η) +
      Inner η (TensorGate (qmaClockTerm m i.castSucc i.castSucc) 1 *ᵥ η) -
      Inner η (TensorGate (qmaClockTerm m i.succ i.castSucc) (U i) *ᵥ η) -
      Inner η (TensorGate (qmaClockTerm m i.castSucc i.succ) ((U i)ᴴ) *ᵥ η))).re =
      (vn (sl η i.succ) + vn (sl η i.castSucc)) / 2 -
        (Inner (sl η i.succ) (U i *ᵥ sl η i.castSucc)).re
  simp only [clock_block_inner, Matrix.one_mulVec, Complex.mul_re, Complex.sub_re, Complex.add_re]
  norm_num [inner_self_re_vn, adjoint_inner_re]
  ring

/-- Only the forward cross term changes when the gate on a propagation edge is replaced. -/
theorem propagation_energy_sub {n m : ℕ} (U V : Fin m → Matrix (Reg n) (Reg n) ℂ)
    (i : Fin m) (η : QState (Fin (m + 1) × Reg n)) :
    qmaEnergy (qmaPropTerm n m U i) η - qmaEnergy (qmaPropTerm n m V i) η =
      -(Inner (sl η i.succ) ((U i - V i) *ᵥ sl η i.castSucc)).re := by
  rw [propagation_energy_cross, propagation_energy_cross]
  simp only [Qatlib.Foundations.PureStateMath.Inner, Matrix.sub_mulVec, dotProduct_sub,
    Complex.sub_re]
  ring

/-- The Hamiltonian energy is the sum of the propagation, initialization, and output penalties. -/
theorem history_energy_sum (C : QmaHistoryCircuit)
    (U : Fin C.gates.length → Matrix (Reg C.qubits) (Reg C.qubits) ℂ)
    (η : QState (Fin (C.gates.length + 1) × Reg C.qubits)) :
    qmaEnergy (qmaHistoryHamiltonian C U) η =
      (∑ i, qmaEnergy (qmaPropTerm C.qubits C.gates.length U i) η) +
      (∑ j ∈ C.initZeroWires, qmaEnergy (qmaInTerm C.qubits C.gates.length j) η) +
      qmaEnergy (qmaOutTerm C.qubits C.gates.length C.outputWire) η := by
  simp only [qmaHistoryHamiltonian, qmaEnergy_foldr, qmaHistoryTerms, List.map_append,
    List.sum_append, qmaHistoryPropTerms, qmaHistoryInTerms, qmaHistoryOutTerm, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Fin.sum_univ_def, Finset.sum_map_toList]

/-- At an in-range clock edge, the gate is the corresponding entry in the verifier word. -/
private theorem qmaGateAt_eq_get (gs : List FiniteGateCode) {t : ℕ} (ht : t < gs.length) :
    qmaGateAt gs t = gs[t] := by
  rw [qmaGateAt, List.drop_eq_getElem_cons ht]

/-- An exact circuit edge acts by a unitary gate. -/
private theorem exact_gate_unitary (C : QmaHistoryCircuit) (i : Fin C.gates.length) :
    qmaExactGates C i ∈ Matrix.unitaryGroup (Reg C.qubits) ℂ := by
  simp only [qmaExactGates, qmaGateAt_eq_get C.gates i.isLt]
  exact finiteCodeMatrix_unitary _ _ (List.all_eq_true.mp C.legal _ (List.getElem_mem i.isLt))

/-- Appending gate words composes their matrices in execution order. -/
private theorem finite_word_append (n : ℕ) (a b : List FiniteGateCode) :
    finiteWordMatrix n (a ++ b) = finiteWordMatrix n b * finiteWordMatrix n a := by
  induction a with
  | nil => simp [finiteWordMatrix]
  | cons g gs ih => simp [finiteWordMatrix, ih, mul_assoc]

/-- Consecutive exact history slices are related by the gate at that edge. -/
private theorem exact_history_step (C : QmaHistoryCircuit) (φ : QState (Reg C.qubits))
    (i : Fin C.gates.length) :
    qmaExactHistory C φ i.succ = qmaExactGates C i *ᵥ qmaExactHistory C φ i.castSucc := by
  change finiteWordMatrix C.qubits (C.gates.take (i.val + 1)) *ᵥ φ =
    qmaExactGates C i *ᵥ (finiteWordMatrix C.qubits (C.gates.take i.val) *ᵥ φ)
  rw [← List.take_concat_get' C.gates i.val i.isLt, finite_word_append, Matrix.mulVec_mulVec]
  simp [finiteWordMatrix, qmaExactGates, qmaGateAt_eq_get C.gates i.isLt]

/-- The squared norm of a difference expands through its real inner product. -/
private theorem vn_sub {ι : Type*} [Fintype ι] (a b : QState ι) :
    vn (a - b) = vn a - 2 * (Inner a b).re + vn b := by
  have h := norm_sub_sq (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b)
  simp only [← WithLp.toLp_sub, norm_toLp, nm_sq, EuclideanSpace.inner_toLp_toLp] at h
  rw [dotProduct_comm b (star a)] at h
  exact h

/-- The gate-prefix propagation residual of a joint clock and work state at one edge. -/
private noncomputable def residual (C : QmaHistoryCircuit)
    (η : QState (Fin (C.gates.length + 1) × Reg C.qubits)) (i : Fin C.gates.length) :
    QState (Reg C.qubits) :=
  sl η i.succ - qmaExactGates C i *ᵥ sl η i.castSucc

/-- For a unitary edge, its exact propagation energy is half the squared Euclidean residual. -/
private theorem propagation_energy (C : QmaHistoryCircuit)
    (η : QState (Fin (C.gates.length + 1) × Reg C.qubits)) (i : Fin C.gates.length) :
    qmaEnergy (qmaPropTerm C.qubits C.gates.length (qmaExactGates C) i) η =
      1 / 2 * vn (residual C η i) := by
  rw [propagation_energy_cross, residual, vn_sub, unitary_preserves_vn (exact_gate_unitary C i)]
  ring

/-- A legal normalized input produces a normalized history with exactly the clock-averaged
rejection probability as energy. -/
theorem exact_history_energy (C : QmaHistoryCircuit) (φ : QState (Reg C.qubits))
    (hlegal : QmaInitLegal C φ) (hφ : Normalized φ) :
    Normalized (qmaHistoryState C φ) ∧
      qmaEnergy (qmaHistoryHamiltonian C (qmaExactGates C)) (qmaHistoryState C φ) =
        (1 - qmaHistoryAcceptProb C φ) / (C.gates.length + 1) := by
  refine ⟨normalized_qmaHistoryState hφ, ?_⟩
  rw [history_energy_sum, qmaEnergy_outTerm C φ hφ]
  have hp : ∀ i : Fin C.gates.length, residual C (qmaHistoryState C φ) i = 0 := by
    intro i
    unfold residual
    apply sub_eq_zero.mpr
    change (_ : ℂ) • qmaExactHistory C φ i.succ =
      qmaExactGates C i *ᵥ ((_ : ℂ) • qmaExactHistory C φ i.castSucc)
    rw [exact_history_step, Matrix.mulVec_smul]
  have hi : ∑ j ∈ C.initZeroWires, qmaEnergy (qmaInTerm C.qubits C.gates.length j)
      (qmaHistoryState C φ) = 0 :=
    Finset.sum_eq_zero fun j hj => qmaEnergy_inTerm_zero C φ j hj hlegal
  simp [propagation_energy, hp, vn_zero, hi]

/-- The norm of the residual at an edge, extended by zero past the last edge. -/
private noncomputable def residualNormAt (C : QmaHistoryCircuit)
    (η : QState (Fin (C.gates.length + 1) × Reg C.qubits)) (i : ℕ) : ℝ :=
  if hi : i < C.gates.length then nm (residual C η ⟨i, hi⟩) else 0

/-- Exact evolution preserves errors already present in a slice. A propagation residual
adds at most its norm to that error at the next slice. -/
private theorem distance_from_initial (C : QmaHistoryCircuit)
    (η : QState (Fin (C.gates.length + 1) × Reg C.qubits)) (t : Fin (C.gates.length + 1)) :
    nm (sl η t - qmaExactHistory C (sl η 0) t) ≤
      ∑ i ∈ Finset.range t.val, residualNormAt C η i := by
  induction t using Fin.induction with
  | zero =>
    rw [show qmaExactHistory C (sl η 0) 0 = sl η 0 from qmaExactHistory_zero _ _, sub_self]
    simp [nm, vn_zero]
  | succ i ih =>
    have hsplit : sl η i.succ - qmaExactHistory C (sl η 0) i.succ =
        residual C η i +
          qmaExactGates C i *ᵥ (sl η i.castSucc - qmaExactHistory C (sl η 0) i.castSucc) := by
      rw [exact_history_step, residual, Matrix.mulVec_sub]
      abel
    rw [hsplit, Fin.val_succ, Finset.sum_range_succ]
    calc
      _ ≤ nm (residual C η i) +
          nm (qmaExactGates C i *ᵥ (sl η i.castSucc - qmaExactHistory C (sl η 0) i.castSucc)) :=
        nm_add_le _ _
      _ ≤ _ := by
        rw [unitary_preserves_nm (exact_gate_unitary C i), residualNormAt, dite_eq_left i.isLt,
          add_comm]
        exact add_le_add_left ih _

/-- The rejecting part is the projection onto basis states with a false output bit. -/
private def reject {n : ℕ} (out : Fin n) (v : QState (Reg n)) : QState (Reg n) :=
  fun y => if y out then 0 else v y

/-- The rejecting projection is a contraction in the Euclidean norm. -/
private theorem reject_norm_le {n : ℕ} (out : Fin n) (v : QState (Reg n)) :
    nm (reject out v) ≤ nm v := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun y _ => by cases hy : y out <;> simp [reject, hy]

/-- The legal-input soundness promise implies a homogeneous lower bound on the rejected norm
after exact evolution, including the zero input. -/
private theorem reject_norm_lower (C : QmaHistoryCircuit) (ε : ℝ) (hε : ε ≤ 1)
    (hsnd : ∀ φ : QState (Reg C.qubits), QmaInitLegal C φ → Normalized φ →
      qmaHistoryAcceptProb C φ ≤ ε)
    (v : QState (Reg C.qubits)) (hv : QmaInitLegal C v) :
    Real.sqrt (1 - ε) * nm v ≤
      nm (reject C.outputWire (finiteWordMatrix C.qubits C.gates *ᵥ v)) := by
  by_cases hn : nm v = 0
  · simpa [hn] using nm_nonneg (reject C.outputWire (finiteWordMatrix C.qubits C.gates *ᵥ v))
  let c : ℂ := (nm v : ℂ)⁻¹
  have hc : (nm v : ℂ) ≠ 0 := by exact_mod_cast hn
  let φ : QState (Reg C.qubits) := c • v
  have hnorm : Normalized φ := by
    change vn (fun y => c * v y) = 1
    rw [vn_smul, ← nm_sq, show ‖c‖ = (nm v)⁻¹ by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nm_nonneg v)]]
    rw [← mul_pow, inv_mul_cancel₀ hn, one_pow]
  have hl : QmaInitLegal C φ := by
    intro y hy
    apply hv y
    intro hz
    exact hy (by simp [φ, hz])
  have hu := finiteWordMatrix_unitary C.qubits C.gates C.legal
  let w := finiteWordMatrix C.qubits C.gates *ᵥ v
  have hsplit : vn (reject C.outputWire w) +
      qmaHistoryAcceptProb C φ * nm v ^ 2 = nm v ^ 2 := by
    have hvw : vn w = nm v ^ 2 := (unitary_preserves_vn hu v).trans (nm_sq v).symm
    rw [qmaHistoryAcceptProb_eq, show finiteWordMatrix C.qubits C.gates *ᵥ φ = c • w by
      exact Matrix.mulVec_smul _ _ _]
    simp only [bornProb_eq_normSq]
    change (∑ y, ‖reject C.outputWire w y‖ ^ 2) +
      (∑ y, if y C.outputWire then ‖c * w y‖ ^ 2 else 0) * nm v ^ 2 = nm v ^ 2
    conv_rhs => rw [← hvw]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    unfold vn
    apply Finset.sum_congr rfl
    intro y _
    have hcNorm : ‖c‖ * nm v = 1 := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nm_nonneg v), hn]
    cases hy : y C.outputWire
    · simp [reject, hy]
    · simp only [reject, hy, ite_true, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_add, norm_mul]
      calc
        (‖c‖ * ‖w y‖) ^ 2 * nm v ^ 2 = (‖c‖ * nm v) ^ 2 * ‖w y‖ ^ 2 := by ring
        _ = ‖w y‖ ^ 2 := by rw [hcNorm]; simp
  apply le_of_sq_le_sq _ (nm_nonneg _)
  change (Real.sqrt (1 - ε) * nm v) ^ 2 ≤ nm (reject C.outputWire w) ^ 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hε), nm_sq (reject C.outputWire w)]
  nlinarith [mul_le_mul_of_nonneg_right (hsnd φ hl hnorm) (sq_nonneg (nm v))]

/-- Uniformly over all normalized joint states, verifier soundness implies a lower bound on
the exact FK energy proportional to the rejection promise and inverse square clock length. -/
theorem exact_energy_lower (C : QmaHistoryCircuit) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hsnd : ∀ φ : QState (Reg C.qubits), QmaInitLegal C φ → Normalized φ →
      qmaHistoryAcceptProb C φ ≤ ε) :
    ∀ η : QState (Fin (C.gates.length + 1) × Reg C.qubits), Normalized η →
      (1 - ε) / (49 * (C.gates.length + 1) ^ 2) ≤
        qmaEnergy (qmaHistoryHamiltonian C (qmaExactGates C)) η := by
  intro η hη
  let m := C.gates.length
  let L : ℝ := (m : ℝ) + 1
  let E := qmaEnergy (qmaHistoryHamiltonian C (qmaExactGates C)) η
  let v : QState (Reg C.qubits) :=
    fun y => if ∀ j ∈ C.initZeroWires, y j = false then sl η 0 y else 0
  let I := ∑ j ∈ C.initZeroWires, qmaEnergy (qmaInTerm C.qubits m j) η
  let O := qmaEnergy (qmaOutTerm C.qubits m C.outputWire) η
  let R := ∑ i : Fin m, vn (residual C η i)
  have hv : QmaInitLegal C v := by
    intro y hy
    by_contra h
    exact hy (by simp [v, h])
  have hE : E = R / 2 + I + O := by
    unfold E R I O m
    rw [history_energy_sum]
    simp only [propagation_energy, ← Finset.mul_sum]
    ring
  have hI : nm (sl η 0 - v) ^ 2 ≤ I := by
    have hterm (j : Fin C.qubits) :
        qmaEnergy (qmaInTerm C.qubits m j) η =
          ∑ y, if y j then ‖sl η 0 y‖ ^ 2 else 0 :=
      slice_test_energy η 0 (fun y => y j)
    rw [nm_sq]
    simp only [vn, I, hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : ∀ j ∈ C.initZeroWires, y j = false
    · have hvy : v y = sl η 0 y := ite_eq_left h
      rw [Pi.sub_apply, hvy, sub_self]
      simpa using (Finset.sum_nonneg (s := C.initZeroWires)
        (f := fun j => if y j then ‖sl η 0 y‖ ^ 2 else 0)
        (fun j _ => by cases y j <;> simp))
    · have hz : v y = 0 := by simp [v, h]
      push Not at h
      obtain ⟨j, hj, hbit⟩ := h
      have ht : y j = true := Bool.eq_true_of_not_eq_false hbit
      simpa [Pi.sub_apply, hz, ht] using
        (Finset.single_le_sum (f := fun k => if y k then ‖sl η 0 y‖ ^ 2 else 0)
          (fun k _ => by cases y k <;> simp) hj)
  have hO : nm (reject C.outputWire (sl η (Fin.last m))) ^ 2 = O := by
    have hmask : (fun y : Reg C.qubits => if y C.outputWire then (0 : ℂ) else 1) =
        (fun y : Reg C.qubits => if !(y C.outputWire) then (1 : ℂ) else 0) := by
      funext y
      cases y C.outputWire <;> rfl
    rw [nm_sq]
    unfold O qmaOutTerm
    rw [hmask, slice_test_energy]
    unfold vn
    exact Finset.sum_congr rfl fun y _ => by cases hy : y C.outputWire <;> simp [reject, hy]
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => vn_nonneg _
  have hI₀ : 0 ≤ I := (sq_nonneg _).trans hI
  have hO₀ : 0 ≤ O := hO ▸ sq_nonneg _
  have hE₀ : 0 ≤ E := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let B := Real.sqrt (L * E)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = L * E := Real.sq_sqrt (mul_nonneg (by linarith) hE₀)
  have hEB : E ≤ B ^ 2 := by rw [hBsq]; exact le_mul_of_one_le_left hE₀ hL
  have hIB : nm (sl η 0 - v) ≤ B := le_of_sq_le_sq (by linarith) hB
  have hOB : nm (reject C.outputWire (sl η (Fin.last m))) ≤ B :=
    le_of_sq_le_sq (by linarith) hB
  have hdist (t : Fin (m + 1)) : nm (sl η t - qmaExactHistory C v t) ≤ 3 * B := by
    let f := residualNormAt C η
    have hf : ∑ i ∈ Finset.range m, f i ^ 2 = R := by
      unfold R
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => f i ^ 2) m]
      apply Finset.sum_congr rfl
      intro i _
      rw [show f i.val = nm (residual C η i) by
        unfold f residualNormAt
        rw [dite_eq_left (show i.val < C.gates.length from i.isLt)], nm_sq]
    have hsum : ∑ i ∈ Finset.range t.val, f i ≤ 2 * B := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range t.val) (f := f)
      rw [Finset.card_range] at hcs
      have hprefix : ∑ i ∈ Finset.range t.val, f i ^ 2 ≤ R := by
        rw [← hf]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun i _ _ => sq_nonneg (f i))
      have htR : (t.val : ℝ) ≤ L := by
        dsimp [L]
        exact_mod_cast (show t.val ≤ m + 1 by omega)
      have hprod : (t.val : ℝ) * (∑ i ∈ Finset.range t.val, f i ^ 2) ≤ 4 * B ^ 2 := by
        have hh : R ≤ 2 * E := by linarith
        calc
          _ ≤ L * (2 * E) := mul_le_mul htR (hprefix.trans hh)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
          _ ≤ _ := by rw [hBsq]; nlinarith
      apply le_of_sq_le_sq (hcs.trans ?_) (by positivity)
      rw [mul_pow]
      norm_num
      exact hprod
    have hdist₀ : nm (sl η t - qmaExactHistory C (sl η 0) t) ≤ 2 * B :=
      (distance_from_initial C η t).trans hsum
    have hunit := finiteWordMatrix_unitary C.qubits (C.gates.take t.val) (finiteWordLegal_take C.legal)
    have hdiff : nm (qmaExactHistory C (sl η 0) t - qmaExactHistory C v t) = nm (sl η 0 - v) := by
      unfold qmaExactHistory
      rw [← Matrix.mulVec_sub, unitary_preserves_nm hunit]
    rw [show sl η t - qmaExactHistory C v t =
        (sl η t - qmaExactHistory C (sl η 0) t) +
          (qmaExactHistory C (sl η 0) t - qmaExactHistory C v t) by abel]
    exact (nm_add_le _ _).trans (by rw [hdiff]; linarith)
  let ρ := Real.sqrt (1 - ε)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ₁ : ρ ≤ 1 := by simpa [ρ] using Real.sqrt_le_sqrt (show 1 - ε ≤ 1 by linarith)
  have hend : ρ * nm v ≤ 4 * B := by
    have hr := reject_norm_lower C ε hε₁ hsnd v hv
    rw [← qmaExactHistory_last C v] at hr
    let a := qmaExactHistory C v (Fin.last m)
    let b := sl η (Fin.last m)
    have hsplit : reject C.outputWire a = reject C.outputWire b -
        reject C.outputWire (b - a) := by
      funext y
      cases hy : y C.outputWire <;> simp [reject, hy]
    change ρ * nm v ≤ nm (reject C.outputWire a) at hr
    rw [hsplit, sub_eq_add_neg] at hr
    have hneg (w : QState (Reg C.qubits)) : nm (-w) = nm w := by simp [nm, vn]
    have h := nm_add_le (reject C.outputWire b) (-reject C.outputWire (b - a))
    rw [hneg] at h
    change nm (reject C.outputWire b + -reject C.outputWire (b - a)) ≤
      nm (reject C.outputWire b) + nm (reject C.outputWire (b - a)) at h
    have hcontract := reject_norm_le C.outputWire (b - a)
    have hd := hdist (Fin.last m)
    change nm (b - a) ≤ 3 * B at hd
    change nm (reject C.outputWire b) ≤ B at hOB
    linarith
  have hslices (t : Fin (m + 1)) : ρ * nm (sl η t) ≤ 7 * B := by
    have hunit := finiteWordMatrix_unitary C.qubits (C.gates.take t.val) (finiteWordLegal_take C.legal)
    have hevo : nm (qmaExactHistory C v t) = nm v := unitary_preserves_nm hunit v
    have ht := nm_add_le (sl η t - qmaExactHistory C v t) (qmaExactHistory C v t)
    change nm (sl η t - qmaExactHistory C v t + qmaExactHistory C v t) ≤
      nm (sl η t - qmaExactHistory C v t) + nm (qmaExactHistory C v t) at ht
    rw [sub_add_cancel, hevo] at ht
    have hbnd : nm (sl η t) ≤ 3 * B + nm v := by linarith [hdist t]
    have h := mul_le_mul_of_nonneg_left hbnd hρ
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ₁) hB]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (t : Fin (m + 1)) _ =>
    pow_le_pow_left₀ (mul_nonneg hρ (nm_nonneg _)) (hslices t) 2
  simp only [mul_pow, nm_sq, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  rw [clock_slice_mass hη, mul_one,
    show ρ ^ 2 = 1 - ε from Real.sq_sqrt (sub_nonneg.mpr hε₁), hBsq] at hsum
  change (1 - ε) / (49 * L ^ 2) ≤ E
  apply (div_le_iff₀ (by positivity)).2
  change 1 - ε ≤ 7 ^ 2 * (L * (L * E)) at hsum
  nlinarith only [hsum]

end Qatlib.Concepts.QmaCompleteness.HistoryHam
