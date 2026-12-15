/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle

/-!
# Exact phase queries for the bent hidden-shift circuit

[HidShiftQuad09], Algorithm 3.1. Translating an input Boolean function
changes its Walsh amplitude by the character of the shift. The supplied
dual phase removes the unshifted signs, so the final Hadamard reads the
shift in the computational basis.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.HidShiftQuad09.BentCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery

/-- The amplitude of a Boolean phase bit. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- Translating a Boolean register is coordinatewise exclusive-or. -/
def shift {n : ℕ} (s x : Reg n) : Reg n := fun j => s j ^^ x j

/-- Translation is an involution even when the shift contains several nonzero bits. -/
theorem shift_twice {n : ℕ} (s : Reg n) : Function.Involutive (shift s) := by
  intro x
  funext j
  unfold shift
  cases s j <;> cases x j <;> rfl

/-- The character multiplying the Walsh coefficient after translation. -/
def character {n : ℕ} (s y : Reg n) : ℂ := ∏ j, sign (y j && s j)

/-- A Walsh column at a translated input differs by the shift character. -/
theorem hadamard_shift {n : ℕ} (s x y : Reg n) :
    HadamardN n y (shift s x) = character s y * HadamardN n y x := by
  rw [hadamardN_apply, hadamardN_apply]
  unfold character
  rw [show (∏ j, sign (y j && s j)) * (((Real.sqrt 2 : ℂ)⁻¹) ^ n *
      ∏ j, (if y j && x j then (-1 : ℂ) else 1)) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ n * ((∏ j, sign (y j && s j)) *
      ∏ j, (if y j && x j then (-1 : ℂ) else 1)) by ring, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold shift sign
  cases s j <;> cases x j <;> cases y j <;> norm_num

/-- The first Hadamard, Boolean phase query and Walsh transform. -/
def spectrum {n : ℕ} (f : Reg n → Bool) : QState (Reg n) :=
  ApplyGate (HadamardN n) (ApplyGate (PhaseOracle f) (Uniform (Reg n)))

/-- The actual shifted phase-query state has the translated Walsh spectrum. -/
theorem shifted_spectrum {n : ℕ} (f : Reg n → Bool) (s : Reg n) (y : Reg n) :
    spectrum (f ∘ shift s) y = character s y * spectrum f y := by
  change (HadamardN n *ᵥ ApplyGate (PhaseOracle (f ∘ shift s)) (Uniform (Reg n))) y =
    character s y * ((HadamardN n *ᵥ ApplyGate (PhaseOracle f) (Uniform (Reg n))) y)
  simp only [Matrix.mulVec, dotProduct, applyGate_phaseOracle, Function.comp_apply]
  let e : Reg n ≃ Reg n := (shift_twice s).toPerm (shift s)
  rw [← Equiv.sum_comp e (fun x => HadamardN n y x *
    ((if f (shift s x) then (-1 : ℂ) else 1) * Uniform (Reg n) x))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change HadamardN n y (shift s x) *
      ((if f (shift s (shift s x)) then (-1 : ℂ) else 1) * Uniform (Reg n) (shift s x)) =
    character s y * (HadamardN n y x * ((if f x then (-1 : ℂ) else 1) * Uniform (Reg n) x))
  rw [shift_twice s x, hadamard_shift]
  have hu : Uniform (Reg n) (shift s x) = Uniform (Reg n) x := rfl
  rw [hu]
  ring

/-- The supplied bent dual is the sign of the unshifted normalized Walsh coefficient. -/
def WalshDual {n : ℕ} (f dual : Reg n → Bool) : Prop :=
  ∀ y, spectrum f y = sign (dual y) * Uniform (Reg n) y

/-- The five chronological steps of the circuit, including the two supplied phase operators. -/
def bentWord {n : ℕ} (g dual : Reg n → Bool) : List (Matrix (Reg n) (Reg n) ℂ) :=
  [HadamardN n, PhaseOracle g, HadamardN n, PhaseOracle dual, HadamardN n]

/-- The Walsh gate is its own inverse with the source's real, symmetric kernel. -/
theorem hadamardN_involutive (n : ℕ) : HadamardN n * HadamardN n = 1 := by
  have H : (HadamardN n)ᴴ = HadamardN n := by
    ext x y
    rw [Matrix.conjTranspose_apply, RCLike.star_def, hadamardN_conj,
      hadamardN_apply, hadamardN_apply]
    simp only [Bool.and_comm]
  have h := Matrix.mem_unitaryGroup_iff.mp (hadamardN_unitary n)
  rwa [Matrix.star_eq_conjTranspose, H] at h

/-- Algorithm 3.1 on the physical gate word returns exactly the hidden shift ket. -/
theorem hidden_shift_circuit {n : ℕ} (f dual : Reg n → Bool) (s : Reg n)
    (hdual : WalshDual f dual) :
    (bentWord (f ∘ shift s) dual).foldl (fun ψ U => ApplyGate U ψ) (Ket (ZeroStr n)) =
      Ket s := by
  simp only [bentWord, List.foldl_cons, List.foldl_nil, applyGate_hadamardN_ket_zero]
  change ApplyGate (HadamardN n) (ApplyGate (PhaseOracle dual) (spectrum (f ∘ shift s))) = _
  have hphase : ApplyGate (PhaseOracle dual) (spectrum (f ∘ shift s)) =
      ApplyGate (HadamardN n) (Ket s) := by
    funext y
    rw [applyGate_phaseOracle, shifted_spectrum, hdual y, applyGate_eq_mulVec_ket,
      hadamardN_apply]
    have hnorm : Uniform (Reg n) y = ((Real.sqrt 2 : ℂ)⁻¹) ^ n := by
      have h := congrFun (applyGate_hadamardN_ket_zero n) y
      rw [applyGate_eq_mulVec_ket, hadamardN_apply_zero_right] at h
      exact h.symm
    rw [hnorm]
    unfold character sign
    cases dual y <;> simp <;> ring
  rw [hphase, ← applyGate_mul, hadamardN_involutive, applyGate_one]

end Qatlib.Papers.HidShiftQuad09.BentCircuit
