/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.NumberTheory.GaussSum
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-field character phase queries

Additive frequencies act on the full field register. Multiplicative characters act on
the unit register, where all character values are phases. Adjoint products yield the
character orthogonality laws in trace form. The trace of a mixed phase product on the
unit register is the Gauss sum on the field. Its normalized matrix element gives the
return probability of the uniform unit state.
-/

namespace Qatlib.Concepts.CharacterSums.FiniteFieldPhaseOracle

open Matrix Qatlib.Foundations.PureStateMath
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Apply the additive phase with frequency `a` to a field register. -/
noncomputable def additiveOracle (ψ : AddChar F ℂ) (a : F) : Matrix F F ℂ :=
  diagonal fun x => ψ (a * x)

/-- Apply the multiplicative phase to a register indexed by nonzero field elements. -/
noncomputable def multiplicativeOracle (χ : MulChar F ℂ) : Matrix Fˣ Fˣ ℂ :=
  diagonal fun u => χ (u : F)

/-- Restrict the additive phase to the same register as a multiplicative query. -/
noncomputable def additiveUnitOracle (ψ : AddChar F ℂ) : Matrix Fˣ Fˣ ℂ :=
  diagonal fun u => ψ (u : F)

omit [DecidableEq F] in
private theorem norm_additive (ψ : AddChar F ℂ) (x : F) : ‖ψ x‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity
    (ψ.val_mem_rootsOfUnity x (Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)))

/-- An additive phase query is unitary on the full field register. -/
theorem additive_oracle_unitary (ψ : AddChar F ℂ) (a : F) :
    additiveOracle ψ a ∈ Matrix.unitaryGroup F ℂ :=
  diagonal_mem_unitaryGroup _ fun x => norm_additive ψ (a * x)

/-- A multiplicative phase query is unitary on the unit register. -/
theorem multiplicative_oracle_unitary (χ : MulChar F ℂ) :
    multiplicativeOracle χ ∈ Matrix.unitaryGroup Fˣ ℂ :=
  diagonal_mem_unitaryGroup _ fun u =>
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)

/-- Restricting the additive phase to nonzero elements still gives a unitary query. -/
theorem additive_unit_oracle_unitary (ψ : AddChar F ℂ) :
    additiveUnitOracle ψ ∈ Matrix.unitaryGroup Fˣ ℂ :=
  diagonal_mem_unitaryGroup _ fun u => norm_additive ψ (u : F)

/-- A multiplicative phase query multiplies each nonzero basis amplitude by its character. -/
theorem apply_multiplicative_oracle (χ : MulChar F ℂ) (v : QState Fˣ) :
    ApplyGate (multiplicativeOracle χ) v = fun u : Fˣ => χ (u : F) * v u :=
  applyGate_diagonal _ _

/-- A field-wide diagonal of raw multiplicative values cannot be unitary because its zero
coordinate is sent to zero. -/
theorem raw_multiplicative_diagonal_not_unitary (χ : MulChar F ℂ) :
    diagonal (fun x : F => χ x) ∉ Matrix.unitaryGroup F ℂ := by
  intro h
  have he := Matrix.mem_unitaryGroup_iff'.mp h
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at he
  have hz := congrArg (fun m : Matrix F F ℂ => m 0 0) he
  simp [MulChar.map_zero] at hz

/-- Two additive phase queries of a primitive character are orthogonal in the trace inner
product unless their frequency labels agree. -/
theorem additive_trace_orthogonality {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a b : F) :
    trace ((additiveOracle ψ b)ᴴ * additiveOracle ψ a) =
      if a = b then (Fintype.card F : ℂ) else 0 := by
  simp only [additiveOracle, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  calc
    _ = ∑ x, ψ (x * (a - b)) := by
      apply Finset.sum_congr rfl
      intro x _
      change star (ψ (b * x)) * ψ (a * x) = _
      rw [RCLike.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift (a - b) hψ]
      by_cases hab : a = b <;> simp [sub_eq_zero, hab]

private theorem sum_units_eq_sum (f : F → ℂ) (h0 : f 0 = 0) :
    (∑ u : Fˣ, f u) = ∑ x : F, f x := by
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : F)), h0, add_zero]
  refine Finset.sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
  · intro u _ v _ huv
    exact Units.ext huv
  · intro x hx
    exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
  · intro u _
    rfl

open scoped Classical in
/-- Two multiplicative phase queries are orthogonal in the trace inner product unless their
characters agree. The diagonal trace is the cardinality of the unit register. -/
theorem multiplicative_trace_orthogonality (χ η : MulChar F ℂ) :
    trace ((multiplicativeOracle η)ᴴ * multiplicativeOracle χ) =
      if χ = η then (Fintype.card Fˣ : ℂ) else 0 := by
  classical
  simp only [multiplicativeOracle, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  have hsum : (∑ u : Fˣ, star (η (u : F)) * χ (u : F)) =
      ∑ u : Fˣ, (χ * η⁻¹) (u : F) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [MulChar.star_apply', MulChar.mul_apply, mul_comm]
  change (∑ u : Fˣ, star (η (u : F)) * χ (u : F)) = _
  rw [hsum]
  by_cases h : χ = η
  · subst η
    simp [MulChar.one_apply_coe]
  · simp only [h, ite_false]
    rw [sum_units_eq_sum (χ * η⁻¹) (MulChar.map_zero _)]
    apply MulChar.sum_eq_zero_of_ne_one
    intro he
    apply h
    calc
      χ = (χ * η⁻¹) * η := by simp [mul_assoc]
      _ = η := by rw [he, one_mul]

/-- The consecutive multiplicative and additive phase queries on the unit register. -/
noncomputable def mixedOracle (χ : MulChar F ℂ) (ψ : AddChar F ℂ) : Matrix Fˣ Fˣ ℂ :=
  multiplicativeOracle χ * additiveUnitOracle ψ

/-- The two-query phase product is unitary. -/
theorem mixed_oracle_unitary (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    mixedOracle χ ψ ∈ Matrix.unitaryGroup Fˣ ℂ :=
  mul_mem (multiplicative_oracle_unitary χ) (additive_unit_oracle_unitary ψ)

/-- Tracing the product on the unit register gives the field Gauss sum. The omitted field
element contributes zero by the extension convention for multiplicative characters. -/
theorem mixed_trace_eq_gauss_sum (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    trace (mixedOracle χ ψ) = gaussSum χ ψ := by
  simp only [mixedOracle, multiplicativeOracle, additiveUnitOracle, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, gaussSum]
  exact sum_units_eq_sum (fun x : F => χ x * ψ x) (by simp [MulChar.map_zero])

/-- The modulus squared of the mixed trace is the field cardinality for a nontrivial
multiplicative character and a primitive additive character. -/
theorem mixed_trace_norm_sq {χ : MulChar F ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Complex.normSq (trace (mixedOracle χ ψ)) = (Fintype.card F : ℝ) := by
  rw [mixed_trace_eq_gauss_sum]
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_gaussSum_eq, mul_comm,
    gaussSum_mul_gaussSum_eq_card hχ hψ, Complex.ofReal_natCast]

/-- Uniform state on the nonzero field elements. -/
noncomputable def uniformUnitState : QState Fˣ :=
  fun _ => ((Real.sqrt (Fintype.card Fˣ : ℝ) : ℝ) : ℂ)⁻¹

private theorem uniform_unit_amplitude_norm_sq (u : Fˣ) :
    Complex.normSq (uniformUnitState u) = (Fintype.card Fˣ : ℝ)⁻¹ := by
  simp [uniformUnitState, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt]

/-- The uniform unit-register state has total Born weight one. -/
theorem uniform_unit_state_normalized : Normalized (uniformUnitState (F := F)) := by
  have hc : (Fintype.card Fˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Normalized, ← Complex.normSq_eq_norm_sq, uniform_unit_amplitude_norm_sq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- The uniform-state matrix element of the mixed query is the Gauss sum divided by the
size of the unit register. -/
theorem uniform_unit_mixed_amplitude (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    Inner uniformUnitState (ApplyGate (mixedOracle χ ψ) uniformUnitState) =
      gaussSum χ ψ / (Fintype.card Fˣ : ℂ) := by
  have hdiag : mixedOracle χ ψ = diagonal (fun u : Fˣ => χ u * ψ u) :=
    Matrix.diagonal_mul_diagonal _ _
  have hsum : gaussSum χ ψ = ∑ u : Fˣ, χ (u : F) * ψ (u : F) :=
    (sum_units_eq_sum (fun x : F => χ x * ψ x) (by simp [MulChar.map_zero])).symm
  rw [inner_apply, hdiag, applyGate_diagonal, hsum]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [show (starRingEnd ℂ) (uniformUnitState u) *
      (χ (u : F) * ψ (u : F) * uniformUnitState u) =
        (χ (u : F) * ψ (u : F)) * (Complex.normSq (uniformUnitState u) : ℂ) by
    rw [Complex.normSq_eq_conj_mul_self]
    ring]
  rw [uniform_unit_amplitude_norm_sq, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- With nontrivial multiplicative and primitive additive characters the probability of
returning to the uniform unit state is `q / (q - 1)^2`. -/
theorem uniform_unit_return_probability {χ : MulChar F ℂ} (hχ : χ ≠ 1)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Complex.normSq (Inner uniformUnitState (ApplyGate (mixedOracle χ ψ) uniformUnitState)) =
      (Fintype.card F : ℝ) / (Fintype.card Fˣ : ℝ) ^ 2 := by
  rw [uniform_unit_mixed_amplitude, Complex.normSq_div, ← mixed_trace_eq_gauss_sum,
    mixed_trace_norm_sq hχ hψ, Complex.normSq_natCast, pow_two]

end Qatlib.Concepts.CharacterSums.FiniteFieldPhaseOracle
