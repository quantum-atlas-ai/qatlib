module

import Qatlib.Papers.PauliChen21.ChannelSpectrum.PauliMixture
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Papers.PauliChen21.ChannelSpectrum

example {n : ℕ} (p : PauliWord n → ℝ) (b : PauliWord n) :
    pauliMixture p (pauliWordOp n b) = pauliEigenvalue p b • pauliWordOp n b :=
  pauli_mixture_on_word p b

example : commutationSign (n := 1) (fun _ => .X) (fun _ => .Z) = -1 := by
  have h : (symplecticForm
      (symplecticX (n := 1) (fun _ => .X), symplecticZ (n := 1) (fun _ => .X))
      (symplecticX (n := 1) (fun _ => .Z), symplecticZ (n := 1) (fun _ => .Z))).val = 1 := by
    decide
  simp [commutationSign, h]

example (est : Fin 3 → ℝ)
    (h₁ : ∀ i, |est i - signedCodeword (0 : Fin 3) false i| < 1 / 2)
    (h₂ : ∀ i, |est i - signedCodeword (1 : Fin 3) true i| < 1 / 2) :
    False := by
  have h : (0 : Fin 3) = 1 := (signed_codeword_unique est h₁ h₂).1
  omega
