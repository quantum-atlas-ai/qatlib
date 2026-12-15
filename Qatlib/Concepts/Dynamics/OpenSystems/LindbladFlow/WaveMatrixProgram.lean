/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import QuantumInfo.ForMathlib.Matrix
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Wave matrix program states

[PatelWilde2023WaveMatrixI], Eq. (1.4), Eq. (2.2), and Lemma 4 in
[arXiv:2307.14932v1](https://arxiv.org/abs/2307.14932v1).

Vectorization encodes a Hilbert–Schmidt normalized jump in two program
registers. The simulator jump factors through an unnormalized contraction
between the system and the second program register, followed by preparation
of a normalized maximally entangled pair. The three reduced dissipator
identities hold with a spectator reference register.
-/

@[expose] public section

namespace Qatlib.Concepts.LindbladFlow.WaveMatrixProgram

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix ComplexOrder

variable {S P T R : Type*}
variable {d : ℕ}

/-- The amplitudes of the wave matrix program in the tensor product basis. -/
def programVector (L : Operator d) : Fin d × Fin d → ℂ := fun p => L p.1 p.2

/-- Vectorization equals applying the jump to the first half of the unnormalized Bell vector. -/
theorem program_vector_eq_tensor (L : Operator d) :
    (TensorGate L (1 : Operator d)) *ᵥ (fun p : Fin d × Fin d => if p.1 = p.2 then 1 else 0) =
      programVector L := by
  funext ⟨i, j⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply, Matrix.one_apply,
    programVector, mul_ite]

/-- The pure program operator, normalized when the jump has Hilbert–Schmidt norm one. -/
noncomputable def programDensity (L : Operator d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (programVector L) (fun p => star (programVector L p))

/-- The squared norm of the vectorized jump is its Hilbert–Schmidt trace. -/
theorem program_norm_eq_trace (L : Operator d) :
    (∑ p : Fin d × Fin d, star (programVector L p) * programVector L p) =
      Matrix.trace (Lᴴ * L) := by
  simp only [Fintype.sum_prod_type, programVector, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- A Hilbert–Schmidt normalized jump gives a positive trace-one program. -/
theorem program_density_properties (L : Operator d) (hL : Matrix.trace (Lᴴ * L) = 1) :
    (programDensity L).PosSemidef ∧ Matrix.trace (programDensity L) = 1 := by
  constructor
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [← program_norm_eq_trace L] at hL
    simpa only [programDensity, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, mul_comm] using hL

/-- Append a vector in a separate register. -/
def appendVector [DecidableEq S] (v : P → ℂ) : Matrix (S × P) S ℂ :=
  fun x y => if x.1 = y then v x.2 else 0

private theorem append_mul_apply [Fintype S] [DecidableEq S] (v : P → ℂ)
    (A : Matrix S T ℂ) (i : S) (p : P) (j : T) :
    (appendVector v * A : Matrix (S × P) T ℂ) (i, p) j = v p * A i j := by
  simp [Matrix.mul_apply, appendVector, ite_mul]

private theorem mul_append_adjoint_apply [Fintype S] [DecidableEq S] (v : P → ℂ)
    (A : Matrix T S ℂ) (i : T) (j : S) (p : P) :
    (A * (appendVector (S := S) v)ᴴ : Matrix T (S × P) ℂ) i (j, p) = A i j * star (v p) := by
  simp [Matrix.mul_apply, appendVector, Matrix.conjTranspose_apply, apply_ite]

private theorem append_adjoint_mul_self [Fintype S] [DecidableEq S] [Fintype P] (v : P → ℂ)
    (hv : ∑ p : P, star (v p) * v p = 1) :
    (appendVector (S := S) v)ᴴ * appendVector (S := S) v = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, Fintype.sum_prod_type_right, appendVector,
      Matrix.conjTranspose_apply, apply_ite, ite_mul]
    exact hv
  · simp [Matrix.mul_apply, Fintype.sum_prod_type_right, appendVector,
      Matrix.conjTranspose_apply, apply_ite, ite_mul, h, Ne.symm h]

private theorem trace_appended [Fintype S] [DecidableEq S] [Fintype P] (v : P → ℂ)
    (hv : ∑ p : P, star (v p) * v p = 1) (A : Matrix S S ℂ) :
    (appendVector v * A * (appendVector v)ᴴ).traceRight = A := by
  ext i j
  change (∑ p : P, (appendVector v * A * (appendVector (S := S) v)ᴴ :
    Matrix (S × P) (S × P) ℂ) (i, p) (j, p)) = A i j
  simp_rw [mul_append_adjoint_apply, append_mul_apply]
  calc
    (∑ p : P, v p * A i j * star (v p)) =
        A i j * ∑ p : P, star (v p) * v p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = A i j := by rw [hv, mul_one]

/-- The normalized maximally entangled vector on the two program registers. -/
noncomputable def bellVector (d : ℕ) (p : Fin d × Fin d) : ℂ :=
  if p.1 = p.2 then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- The normalized maximally entangled vector has squared norm one. -/
theorem bell_vector_normalized (hd : 0 < d) :
    (∑ p : Fin d × Fin d, star (bellVector d p) * bellVector d p) = 1 := by
  have hn : (0 : ℝ) < d := by exact_mod_cast hd
  have hdg (i : Fin d) : (∑ j : Fin d, star (bellVector d (i, j)) * bellVector d (i, j)) =
      (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [bellVector]
    · intro j _ h
      simp [bellVector, Ne.symm h]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [hdg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast (show (d : ℝ) * ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹) = 1 by
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
    exact mul_inv_cancel₀ hn.ne')

/-- A reference and system index share the first factor of the joint register. -/
abbrev Register (R : Type*) (d : ℕ) := (R × Fin d) × (Fin d × Fin d)

/-- Identify the system index with the second program index and retain the first program index. -/
def contractProgram [DecidableEq R] (d : ℕ) : Matrix (R × Fin d) (Register R d) ℂ :=
  fun u x => if u.1 = x.1.1 ∧ u.2 = x.2.1 ∧ x.1.2 = x.2.2 then 1 else 0

/-- Lift a jump to act trivially on the reference register. -/
def liftJump [DecidableEq R] (L : Operator d) : Matrix (R × Fin d) (R × Fin d) ℂ :=
  fun x y => if x.1 = y.1 then L x.2 y.2 else 0

/-- The lifted jump is the tensor product of the reference identity and the system jump. -/
theorem lift_jump_eq_tensor [DecidableEq R] (L : Operator d) :
    liftJump (R := R) L = TensorGate (1 : Matrix R R ℂ) L := by
  ext ⟨r, i⟩ ⟨s, j⟩
  by_cases h : r = s <;> simp [liftJump, tensorGate_apply, h]

variable [Fintype R] [DecidableEq R]

/-- Contraction of the appended wave matrix applies the encoded jump to the system. -/
theorem contract_appended_program (L : Operator d) :
    contractProgram (R := R) d * appendVector (programVector L) = liftJump L := by
  ext ⟨r, i⟩ ⟨s, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (s, j)]
  · rw [Finset.sum_eq_single (i, j)]
    · by_cases hrs : r = s <;> simp [contractProgram, appendVector, liftJump, programVector, hrs]
    · rintro ⟨a, b⟩ _ hne
      have h : ¬ (i = a ∧ j = b) := fun h => hne (Prod.ext h.1.symm h.2.symm)
      by_cases hrs : r = s <;> simp [contractProgram, h, hrs]
    · simp
  · intro x _ h
    simp [appendVector, h]
  · simp

private theorem contract_adjoint_mul (A : Matrix (R × Fin d) (R × Fin d) ℂ)
    (r s : R) (i j a b : Fin d) :
    ((contractProgram (R := R) d)ᴴ * A) ((r, i), (a, b)) (s, j) =
      if i = b then A (r, a) (s, j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (r, a)]
  · by_cases h : i = b <;> simp [Matrix.conjTranspose_apply, contractProgram, h]
  · rintro ⟨t, k⟩ _ hne
    have h : ¬ (t = r ∧ k = a ∧ i = b) := fun h => hne (Prod.ext h.1 h.2.1)
    change star (if t = r ∧ k = a ∧ i = b then (1 : ℂ) else 0) * A (t, k) (s, j) = 0
    rw [ite_eq_right h, star_zero, zero_mul]
  · simp

private theorem trace_contraction_appended (L : Operator d)
    (A : Matrix (R × Fin d) (R × Fin d) ℂ) :
    ((contractProgram (R := R) d)ᴴ * A * (appendVector (programVector L))ᴴ).traceRight =
      (liftJump L)ᴴ * A := by
  ext ⟨r, i⟩ ⟨s, j⟩
  change (∑ p : Fin d × Fin d,
    ((contractProgram (R := R) d)ᴴ * A * (appendVector (S := R × Fin d) (programVector L))ᴴ :
      Matrix (Register R d) (Register R d) ℂ) ((r, i), p) ((s, j), p)) = _
  simp only [Fintype.sum_prod_type, mul_append_adjoint_apply, contract_adjoint_mul,
    programVector, ite_mul, zero_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp [Matrix.conjTranspose_apply, liftJump, mul_comm]
  · intro t _ h
    simp [Matrix.conjTranspose_apply, liftJump, h]
  · simp

/-- The joint input is the tensor product of the state and the program density. -/
noncomputable def waveInput (L : Operator d) (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) :
    Matrix (Register R d) (Register R d) ℂ :=
  appendVector (programVector L) * ρ * (appendVector (programVector L))ᴴ

/-- The embedding representation has the usual tensor-product entries. -/
theorem wave_input_eq_tensor (L : Operator d) (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) :
    waveInput L ρ = TensorGate ρ (programDensity L) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [waveInput, mul_append_adjoint_apply, append_mul_apply, tensorGate_apply]
  simp only [programDensity, Matrix.vecMulVec_apply]
  ring

/-- The simulator jump in Eq. (2.2), factored as contraction and then Bell preparation. -/
noncomputable def waveJump (R : Type*) [Fintype R] [DecidableEq R] (d : ℕ) :
    Matrix (Register R d) (Register R d) ℂ :=
  appendVector (S := R × Fin d) (bellVector d) * contractProgram (R := R) d

/-- The entry formula for the simulator jump in Eq. (A.11). -/
theorem wave_jump_apply (r s : R) (i j a b c e : Fin d) :
    waveJump R d ((r, i), (a, b)) ((s, j), (c, e)) =
      if r = s ∧ i = c ∧ j = e ∧ a = b then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [waveJump, append_mul_apply]
  simp only [contractProgram, bellVector]
  split_ifs <;> simp_all

/-- The simulator jump acting on an appended program leaves the encoded system jump and
a fresh Bell pair. -/
theorem wave_jump_on_program (L : Operator d) :
    waveJump R d * appendVector (S := R × Fin d) (programVector L) =
      appendVector (S := R × Fin d) (bellVector d) * liftJump L := by
  rw [waveJump, Matrix.mul_assoc, contract_appended_program]

/-- The jump term reduces to the encoded jump term, including on a reference extension. -/
theorem reduced_wave_jump (hd : 0 < d) (L : Operator d)
    (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) :
    (waveJump R d * waveInput L ρ * (waveJump R d)ᴴ).traceRight =
      liftJump L * ρ * (liftJump L)ᴴ := by
  have h :
      waveJump R d * waveInput L ρ * (waveJump R d)ᴴ =
        (waveJump R d * appendVector (S := R × Fin d) (programVector L)) * ρ *
          (waveJump R d * appendVector (S := R × Fin d) (programVector L) :
            Matrix (Register R d) (R × Fin d) ℂ)ᴴ := by
    simp only [waveInput, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h, wave_jump_on_program, Matrix.conjTranspose_mul]
  let V := appendVector (S := R × Fin d) (bellVector d)
  let J : Matrix (R × Fin d) (R × Fin d) ℂ := liftJump L
  change ((V * J) * ρ * (Jᴴ * Vᴴ)).traceRight = J * ρ * Jᴴ
  have hAssoc : (V * J) * ρ * (Jᴴ * Vᴴ) = V * (J * ρ * Jᴴ) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hAssoc]
  exact trace_appended (bellVector d) (bell_vector_normalized hd) (J * ρ * Jᴴ)

/-- The first anticommutator term reduces to left multiplication by the encoded squared jump. -/
theorem reduced_wave_left (hd : 0 < d) (L : Operator d)
    (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) :
    ((waveJump R d)ᴴ * waveJump R d * waveInput L ρ).traceRight =
      (liftJump L)ᴴ * liftJump L * ρ := by
  have hBell : (appendVector (S := R × Fin d) (bellVector d))ᴴ *
      appendVector (S := R × Fin d) (bellVector d) = 1 :=
    append_adjoint_mul_self (S := R × Fin d) _ (bell_vector_normalized hd)
  have hNormal : (waveJump R d)ᴴ * waveJump R d =
      (contractProgram (R := R) d)ᴴ * contractProgram d := by
    let C := contractProgram (R := R) d
    let V := appendVector (S := R × Fin d) (bellVector d)
    change (V * C)ᴴ * (V * C) = Cᴴ * C
    calc
      (V * C)ᴴ * (V * C) = Cᴴ * (Vᴴ * V) * C := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Cᴴ * C := by rw [hBell, Matrix.mul_one]
  have hMiddle : (waveJump R d)ᴴ * waveJump R d * waveInput L ρ =
      (contractProgram (R := R) d)ᴴ * (liftJump L * ρ) *
        (appendVector (S := R × Fin d) (programVector L))ᴴ := by
    let C := contractProgram (R := R) d
    let V := appendVector (S := R × Fin d) (programVector L)
    rw [hNormal, waveInput]
    calc
      (Cᴴ * C) * (V * ρ * Vᴴ) = Cᴴ * ((C * V) * ρ) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [contract_appended_program]
  rw [hMiddle, trace_contraction_appended, Matrix.mul_assoc]

omit [Fintype R] [DecidableEq R] in
private theorem trace_right_adjoint (A : Matrix (Register R d) (Register R d) ℂ) :
    (Aᴴ).traceRight = (A.traceRight)ᴴ := by
  ext i j
  simp [Matrix.traceRight, Matrix.conjTranspose_apply, star_sum]

/-- The other anticommutator term reduces to right multiplication by the squared jump. -/
theorem reduced_wave_right (hd : 0 < d) (L : Operator d)
    (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) :
    (waveInput L ρ * (waveJump R d)ᴴ * waveJump R d).traceRight =
      ρ * (liftJump L)ᴴ * liftJump L := by
  have h := congrArg Matrix.conjTranspose (reduced_wave_left hd L ρᴴ)
  simpa only [← trace_right_adjoint, waveInput, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h

/-- A single jump dissipator in the Schrödinger picture. -/
noncomputable def dissipator {I : Type*} [Fintype I] (J ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  J * ρ * Jᴴ - (1 / 2 : ℂ) • (Jᴴ * J * ρ + ρ * Jᴴ * J)

/-- The derivative of a single simulator step reduces exactly to the target dissipator. -/
theorem reduced_wave_dissipator (hd : 0 < d) (L : Operator d)
    (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) :
    (dissipator (waveJump R d) (waveInput L ρ)).traceRight = dissipator (liftJump L) ρ := by
  rw [dissipator, Matrix.traceRight_sub, Matrix.traceRight_smul, Matrix.traceRight_add,
    reduced_wave_jump hd, reduced_wave_left hd, reduced_wave_right hd, dissipator]

/-- A normalized program leaves the initial reduced input unchanged before simulation. -/
theorem reduced_wave_input (L : Operator d) (hL : Matrix.trace (Lᴴ * L) = 1)
    (ρ : Matrix (R × Fin d) (R × Fin d) ℂ) : (waveInput L ρ).traceRight = ρ :=
  trace_appended _ ((program_norm_eq_trace L).trans hL) ρ

end Qatlib.Concepts.LindbladFlow.WaveMatrixProgram
