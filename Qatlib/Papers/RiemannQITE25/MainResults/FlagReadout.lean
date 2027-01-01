/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagChannel
public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.Instrument

@[expose] public section

/-!
# The full three-wire measurement and its restriction to an AND

One Kraus operator per fine record acts on the two controls and their
computed flag. Its output retains the controls. Trace preservation is
required on the entire input register, including states outside the
AND code. Recovery of the encoded input is a nonselective condition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout

open Matrix
open Qatlib.Foundations.MatrixAlgebra.ProjectiveFix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction

/-- A resolved branch discards the measured flag. -/
abbrev Readout := Matrix Pair (Pair × Bool) ℂ

/-- The flag computed on a clean target, with the phase convention of
the chosen writer. The desired variable phase is included in the input. -/
def code (d : Pair → ℂ) : Matrix (Pair × Bool) Pair ℂ :=
  Matrix.of fun y x => if y = (x,x.1 && x.2) then d x else 0

/-- Each column reads the matching value of the AND. -/
theorem column (K : Readout) (d : Pair → ℂ) (y x : Pair) :
    (K * code d) y x = K y (x, x.1 && x.2) * d x := by
  simp [Matrix.mul_apply,code]

variable {J : Type*} [Fintype J] {K : J → Readout} {d : Pair → ℂ}

/-- Ignoring the classical record recovers the entire input channel,
including all coherences. -/
def Erases (K : J → Readout) (d : Pair → ℂ) : Prop :=
  ∀ ρ, kraus (fun j => K j * code d) ρ = ρ

/-- The common scalar of a recovered branch, read off the 00 column. -/
def amplitude (K : Readout) (d : Pair → ℂ) : ℂ :=
  (K * code d) (false,false) (false,false)

/-- The derived action holds on the entire logical subspace. -/
theorem effective (he : Erases K d) (j : J) :
    K j * code d = amplitude (K j) d • 1 :=
  FlagChannel.scalar he (false,false) j

/-- The logical probabilities sum to one. -/
theorem unit_mass (he : Erases K d) :
    ∑ j, ‖amplitude (K j) d‖ ^ 2 = 1 :=
  FlagChannel.normalized he (false,false)

/-- Reindexing the individual wires as finite registers preserves completeness. -/
theorem completeness (hc : ∑ j, (K j)ᴴ * K j = 1)
    (p : Fin 4 ≃ Pair) (q : Fin 8 ≃ Pair × Bool) :
    ∑ j, ((K j).submatrix p q)ᴴ * (K j).submatrix p q = 1 := by
  simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  rw [← Matrix.submatrix_one_equiv q,← hc]
  ext x y
  simp only [Matrix.sum_apply,Matrix.submatrix_apply]

/-- The complete rectangular family is a quantum instrument with
four output basis states and eight input basis states. -/
def instrument (hc : ∑ j, (K j)ᴴ * K j = 1)
    (p : Fin 4 ≃ Pair) (q : Fin 8 ≃ Pair × Bool) : Instrument J 8 4 :=
  Instrument.ofKraus (fun j => (K j).submatrix p q) (completeness hc p q)

/-- The probability calculated from the instrument agrees with the
derived weight for every trace-one encoded density matrix. -/
theorem probability (hc : ∑ j, (K j)ᴴ * K j = 1) (he : Erases K d)
    (p : Fin 4 ≃ Pair) (q : Fin 8 ≃ Pair × Bool) (j : J)
    {ρ : Matrix Pair Pair ℂ} (hρ : ρ.trace = 1) :
    instrumentProb (instrument hc p q) ((code d * ρ * (code d)ᴴ).submatrix q q) j =
      ‖amplitude (K j) d‖ ^ 2 := by
  let z := amplitude (K j) d
  have hb : K j * (code d * ρ * (code d)ᴴ) * (K j)ᴴ = (z * star z) • ρ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (_ * _) _ (K j)ᴴ,
      ← Matrix.conjTranspose_mul,effective he]
    simp [z,smul_smul,mul_comm]
  simp only [instrumentProb,instrument,Instrument.ofKraus_branch,
    Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hb,Matrix.submatrix_smul]
  simp [z,hρ,Complex.mul_conj,Complex.sq_norm]

end Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout
