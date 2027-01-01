/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SuzukiCollision

@[expose] public section

/-!
# The full even-order schedule and exponential gate count

All stages at every label are charged. The mass uses the physical
`1/m` and `1/√τ` factors of the same word as the error estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {D L m : ℕ}

private theorem system_norm (X : Operator D) : ‖system X‖ = ‖X‖ := by
  rw [system, l2_norm_kronecker, norm_one, mul_one]

private theorem environment_norm (D : ℕ) (ω : ℝ) : ‖environment D ω‖ ≤ |ω| := by
  rw [environment, Thermal.energy, l2_norm_kronecker, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary, mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) (l2_norm_unitary_le_one (one_mem _))

theorem family_mass (m : ℕ) (H : Fin L → Operator D) (V : Operator D) (ω τ : ℝ) :
    (∑ j, ‖family m H V ω τ j‖) ≤
      (∑ j, ‖H j‖) / m + |ω| + ‖Thermal.interaction V‖ / Real.sqrt τ := by
  rw [Fin.sum_univ_succ]
  simp only [family, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg τ), Complex.norm_natCast, system_norm,
    Finset.sum_div, inv_mul_eq_div]
  linarith [environment_norm D ω]

theorem physical_mass (m : ℕ) (H : Fin L → Operator D) (V : Operator D) (ω τ : ℝ) (k : ℕ) :
    mass (family m H V ω τ) k τ ≤
      ((3 : ℝ) ^ k + 1) * ((∑ j, ‖H j‖) / m + |ω| +
        ‖Thermal.interaction V‖ / Real.sqrt τ) * |τ| := by
  have h := family_mass m H V ω τ
  unfold mass
  rw [add_mul ((3 : ℝ)^k) 1, one_mul]
  refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h
    (by positivity)) ((norm_sum_le _ _).trans h)) (abs_nonneg _)

/-- Arbitrary positive even order, with integer repetitions for each label.
The charge counts individual exponentials in the complete unfused circuit. -/
theorem suzuki_run {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    {H : Fin L → Operator D} (hh : ∀ j, (H j).IsHermitian) (hH : ∑ j, H j = G.ham)
    (hm : 0 < m) (h : Thermal.Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (k : ℕ) :
    let n := count hm G V ω t ε
    let τ := t / n
    let δ := tolerance m n ε
    let K := terms H V ω τ
    let W := fun i => suzukiWord (K i) k τ δ
    let r := fun i => subdivisions (2*k+2) (mass (K i) k τ) δ
    Executes G (fun i => (W i).prod) p n t ε ∧
      charge n (fun i => (W i).length) = n * ((L+2) * suzukiStages (k+1)) * ∑ i, r i ∧
      ∀ i, 0 < r i ∧ (r i : ℝ) ≤ threshold (2*k+2) (mass (K i) k τ) δ + 1 := by
  let n := count hm G V ω t ε
  let τ := t / n
  let δ := tolerance m n ε
  let K := terms H V ω τ
  let W := fun i => suzukiWord (K i) k τ δ
  let r := fun i => subdivisions (2*k+2) (mass (K i) k τ) δ
  obtain ⟨hn,_,ha⟩ := Execution.schedule hm h hp ω ht he
  have hd : 0 < δ := tolerance_pos hm hn he
  have hu (i) := suzuki_spec (family_hermitian m hh (V i) (ω i) τ) k τ hd
  refine ⟨ha _ (fun i => (hu i).1) ?_,?_,fun i => (hu i).2.2.2⟩
  · intro i
    rw [← terms_sum hH]
    exact (hu i).2.2.1
  · change charge n (fun i => (W i).length) = n * ((L+2) * suzukiStages (k+1)) * ∑ i, r i
    rw [charge_eq, Nat.mul_assoc]
    apply congrArg (n * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hu i).2.1

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
