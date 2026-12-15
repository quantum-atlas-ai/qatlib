/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.QmaCompleteness.HistoryHam.ExactEnergy
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Chebyshev

/-!
# Stability of history energy under gate rounding

The variational energy changes by at most the largest gate replacement error in the
Euclidean operator norm. Adjacent clock slices share the unit normalization budget,
so this estimate has no multiplicative clock-length loss. Entrywise dyadic rounding
then yields both energy bounds at any chosen precision. The conclusions concern the
abstract clock and the Hamiltonian with unchanged input and output penalties.
-/

@[expose] public section

namespace Qatlib.Concepts.QmaCompleteness.HistoryHam

open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators Classical

set_option autoImplicit false

/-- The Euclidean operator error budget for rounding a gate on `n` wires at `b` bits
of precision. It is the work-register dimension times the entrywise error bound. -/
noncomputable def gateRoundingBudget (n b : ℕ) : ℝ :=
  (Fintype.card (Reg n) : ℝ) * (1 / (2 : ℝ) ^ b)

/-- The dimension-scaled gate rounding budget is nonnegative. -/
private theorem gate_rounding_budget_nonneg (n b : ℕ) : 0 ≤ gateRoundingBudget n b := by
  unfold gateRoundingBudget
  positivity

/-- Both components of a complex entry are rounded with at most half-grid error. -/
private theorem round_entry_error (b : ℕ) (z : ℂ) :
    ‖qmaRoundC b z - z‖ ≤ 1 / (2 : ℝ) ^ b := by
  have hD : (0 : ℝ) < 2 ^ b := by positivity
  have hcoord (x : ℝ) :
      |(⌊x * 2 ^ b + 1 / 2⌋ : ℝ) / 2 ^ b - x| ≤ (1 / 2) / 2 ^ b := by
    rw [show (⌊x * 2 ^ b + 1 / 2⌋ : ℝ) / 2 ^ b - x =
      ((⌊x * 2 ^ b + 1 / 2⌋ : ℝ) - x * 2 ^ b) / 2 ^ b by
        rw [sub_div, mul_div_cancel_right₀ _ hD.ne']]
    rw [abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x * 2 ^ b + 1 / 2),
      Int.lt_floor_add_one (x * 2 ^ b + 1 / 2)]
  have hcast : (((2 : ℝ) ^ b : ℝ) : ℂ) = (2 : ℂ) ^ b := by
    rw [Complex.ofReal_pow]
    norm_num
  have hround : qmaRoundC b z =
      (((⌊z.re * 2 ^ b + 1 / 2⌋ : ℝ) / 2 ^ b : ℝ) : ℂ) +
        Complex.I * (((⌊z.im * 2 ^ b + 1 / 2⌋ : ℝ) / 2 ^ b : ℝ) : ℂ) := by
    rw [qmaRoundC, add_div, mul_div_assoc]
    simp only [Complex.ofReal_div, Complex.ofReal_intCast, hcast]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [hround, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
  exact (add_le_add (hcoord z.re) (hcoord z.im)).trans_eq (by ring)

/-- Entrywise control of a square matrix bounds its Euclidean action by the dimension
times the entry bound. -/
private theorem matrix_action_le_of_entry_bound {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : QState ι) {d : ℝ} (hd : 0 ≤ d)
    (hA : ∀ y z, ‖A y z‖ ≤ d) : nm (A *ᵥ v) ≤ (Fintype.card ι : ℝ) * d * nm v := by
  have hrow (y : ι) : ‖(A *ᵥ v) y‖ ≤ d * ∑ z, ‖v z‖ := by
    change ‖∑ z, A y z * v z‖ ≤ _
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA y z) (norm_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (nm_nonneg _))
  rw [nm_sq, mul_pow, nm_sq]
  have hcs : (∑ z, ‖v z‖) ^ 2 ≤ (Fintype.card ι : ℝ) * vn v := by
    simpa [vn] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun z => ‖v z‖)
  calc
    vn (A *ᵥ v) ≤ ∑ y : ι, (d * ∑ z, ‖v z‖) ^ 2 :=
      Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hrow y) 2
    _ = ((Fintype.card ι : ℝ) * d ^ 2) * (∑ z, ‖v z‖) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
      ring
    _ ≤ ((Fintype.card ι : ℝ) * d ^ 2) * ((Fintype.card ι : ℝ) * vn v) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-- Entrywise dyadic rounding incurs Euclidean operator error at most the dimension times
the entrywise error scale. -/
theorem rounded_gate_operator_error (C : QmaHistoryCircuit) (b : ℕ) (i : Fin C.gates.length) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Reg C.qubits)
      (qmaRoundedGates C b i - qmaExactGates C i)‖
      ≤ gateRoundingBudget C.qubits b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (gate_rounding_budget_nonneg _ _)
  intro x
  rw [← WithLp.toLp_ofLp (p := 2) x, Matrix.toEuclideanCLM_toLp, norm_toLp, norm_toLp]
  apply matrix_action_le_of_entry_bound _ _ (by positivity)
  intro y z
  exact round_entry_error b (qmaExactGates C i y z)

/-- The absolute real part of a coordinate inner product is bounded by the product of the
Euclidean norms. -/
private theorem abs_re_inner_le {ι : Type*} [Fintype ι] (v w : QState ι) :
    |(∑ j, star (v j) * w j).re| ≤ nm v * nm w := by
  have heq : (∑ j, star (v j) * w j) =
      inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq, ← norm_toLp v, ← norm_toLp w]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)

/-- A uniform per-gate operator error bounds the absolute change in variational energy
for every normalized joint state. Neither gate family needs to be unitary for this estimate. -/
theorem energy_difference_le_gate_error (C : QmaHistoryCircuit)
    (U V : Fin C.gates.length → Matrix (Reg C.qubits) (Reg C.qubits) ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hUV : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Reg C.qubits) (U i - V i)‖ ≤ δ) :
    ∀ η : QState (Fin (C.gates.length + 1) × Reg C.qubits), Normalized η →
      |qmaEnergy (qmaHistoryHamiltonian C U) η - qmaEnergy (qmaHistoryHamiltonian C V) η| ≤ δ := by
  intro η hη
  rw [history_energy_sum, history_energy_sum]
  let p := fun (i : Fin C.gates.length) => sl η i.succ
  let q := fun (i : Fin C.gates.length) => sl η i.castSucc
  let d := fun i => (∑ y, star (p i y) * ((U i - V i) *ᵥ q i) y).re
  have hd : ∀ i, qmaEnergy (qmaPropTerm C.qubits C.gates.length U i) η -
      qmaEnergy (qmaPropTerm C.qubits C.gates.length V i) η = -d i := by
    exact fun i => propagation_energy_sub U V i η
  have hpoint (i : Fin C.gates.length) : |d i| ≤ δ * ((vn (p i) + vn (q i)) / 2) := by
    have hnorm : nm ((U i - V i) *ᵥ q i) ≤ δ * nm (q i) := by
      rw [← norm_toLp, ← Matrix.toEuclideanCLM_toLp, ← norm_toLp]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hUV i) (norm_nonneg _))
    calc
      |d i| ≤ nm (p i) * nm ((U i - V i) *ᵥ q i) := abs_re_inner_le _ _
      _ ≤ nm (p i) * (δ * nm (q i)) :=
        mul_le_mul_of_nonneg_left hnorm (nm_nonneg _)
      _ ≤ δ * ((vn (p i) + vn (q i)) / 2) := by
        have h := sq_nonneg (nm (p i) - nm (q i))
        rw [sub_sq, nm_sq, nm_sq] at h
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ
  have hp : ∑ i, vn (p i) ≤ 1 := by
    have h := clock_slice_mass hη
    rw [Fin.sum_univ_succ] at h
    change vn (sl η 0) + (∑ i, vn (p i)) = 1 at h
    linarith [vn_nonneg (sl η 0)]
  have hq : ∑ i, vn (q i) ≤ 1 := by
    have h := clock_slice_mass hη
    rw [Fin.sum_univ_castSucc] at h
    change (∑ i, vn (q i)) + vn (sl η (Fin.last C.gates.length)) = 1 at h
    linarith [vn_nonneg (sl η (Fin.last C.gates.length))]
  rw [show ∀ a b c e : ℝ, a + c + e - (b + c + e) = a - b by intros; ring,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hd i)]
  simp only [Finset.sum_neg_distrib, abs_neg]
  calc
    |∑ i, d i| ≤ ∑ i, |d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, δ * ((vn (p i) + vn (q i)) / 2) := Finset.sum_le_sum fun i _ => hpoint i
    _ ≤ δ := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      have hs : ((∑ i, vn (p i)) + (∑ i, vn (q i))) / 2 ≤ 1 := by linarith
      exact (mul_le_mul_of_nonneg_left hs hδ).trans_eq (mul_one δ)

/-- At arbitrary dyadic precision, the normalized exact history of a legal input has rounded
energy at most its clock-averaged rejection probability plus the rounding budget. -/
theorem rounded_history_energy_upper (C : QmaHistoryCircuit) (b : ℕ) (φ : QState (Reg C.qubits))
    (hlegal : QmaInitLegal C φ) (hφ : Normalized φ) :
    Normalized (qmaHistoryState C φ) ∧
      qmaEnergy (qmaHistoryHamiltonian C (qmaRoundedGates C b)) (qmaHistoryState C φ) ≤
        (1 - qmaHistoryAcceptProb C φ) / (C.gates.length + 1) + gateRoundingBudget C.qubits b := by
  obtain ⟨hη, hE⟩ := exact_history_energy C φ hlegal hφ
  have h := energy_difference_le_gate_error C (qmaRoundedGates C b) (qmaExactGates C)
    (gateRoundingBudget C.qubits b) (gate_rounding_budget_nonneg _ _) (rounded_gate_operator_error C b) _ hη
  exact ⟨hη, by rw [hE] at h; linarith [(abs_le.mp h).2]⟩

/-- The exact inverse-square soundness bound survives gate rounding up to the uniform
rounding budget, for every normalized joint state. -/
theorem rounded_energy_lower (C : QmaHistoryCircuit) (b : ℕ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hsnd : ∀ φ : QState (Reg C.qubits), QmaInitLegal C φ → Normalized φ →
      qmaHistoryAcceptProb C φ ≤ ε) :
    ∀ η : QState (Fin (C.gates.length + 1) × Reg C.qubits), Normalized η →
      (1 - ε) / (49 * (C.gates.length + 1) ^ 2) - gateRoundingBudget C.qubits b ≤
        qmaEnergy (qmaHistoryHamiltonian C (qmaRoundedGates C b)) η := by
  intro η hη
  have h := energy_difference_le_gate_error C (qmaRoundedGates C b) (qmaExactGates C)
    (gateRoundingBudget C.qubits b) (gate_rounding_budget_nonneg _ _) (rounded_gate_operator_error C b) η hη
  linarith [(abs_le.mp h).1, exact_energy_lower C ε hε₀ hε₁ hsnd η hη]

end Qatlib.Concepts.QmaCompleteness.HistoryHam
