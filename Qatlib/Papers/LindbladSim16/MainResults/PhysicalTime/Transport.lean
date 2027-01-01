/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Terms

@[expose] public section

/-!
# Trading physical time against a Hamiltonian coefficient scale
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {D m : ℕ} {S : Spec D m} {X Y P : Operator D} {a b r : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {q n : ℕ} {t c : ℝ}

/-- Multiply all coefficients of a single Pauli row by c, leaving the
gates and their phases unchanged. -/
def multiply (u : Terms D q) (c : ℝ) : Terms D q :=
  ⟨fun i => (c:ℂ)*u.coeff i,u.gate,u.unitary⟩

theorem op (u : Terms D q) (c : ℝ) :
    (multiply u c).op = (c:ℂ) • u.op := by
  simp only [Terms.op,multiply,mul_smul,Finset.smul_sum]

theorem printed {u : Terms D q} {d : Fin D ≃ Reg n}
    (h : Printed u d) (hc : 0 ≤ c) : Printed (multiply u c) d := by
  intro i
  obtain ⟨β,θ,hβ,hθ,v,hv,he⟩ := h i
  exact ⟨_,θ,mul_nonneg hc hβ,hθ,v,by simp [multiply,hv],he⟩

/-- Multiply only the Hamiltonian. We use this operation with zero
jump operators. -/
def rescale (L : Lists D m q) (c : ℝ) : Lists D m q where
  energy := multiply L.energy c
  hermitian := by
    rw [Matrix.IsHermitian,op,Matrix.conjTranspose_smul,L.hermitian.eq,
      Complex.star_def,Complex.conj_ofReal]
  jumps := L.jumps

private theorem isolated (S : Spec D m) (hj : ∀ i, S.jump i = 0) (X : Operator D) :
    S.generator X = (-Complex.I) • (S.ham*X) + Complex.I • (X*S.ham) := by
  rw [Spec.generator_apply,Spec.drift_adjoint,Spec.drift,gain_apply]
  simp only [gram,hj,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,
    Finset.sum_const_zero,smul_zero,sub_zero,Matrix.smul_mul,Matrix.mul_smul,add_zero]

theorem generator (L : Lists D m q) (hj : ∀ i, L.spec.jump i = 0) (ht : 0 < t)
    (X : Operator D) :
    (t:ℂ) • (rescale L t⁻¹).spec.generator X = L.spec.generator X := by
  rw [isolated _ (show ∀ i, (rescale L t⁻¹).spec.jump i = 0 from hj),
    isolated _ hj]
  have h : (rescale L t⁻¹).spec.ham = ((t:ℂ)⁻¹) • L.spec.ham := by
    rw [←Complex.ofReal_inv]
    exact op _ _
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [h,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_comm (t:ℂ) (-Complex.I),
    smul_comm (t:ℂ) Complex.I,smul_inv_smul₀ ht',smul_inv_smul₀ ht']

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
