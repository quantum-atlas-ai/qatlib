/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.SharedInput

@[expose] public section


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators ComplexOrder
namespace QatlibTests.SCWFSharedCopyPhases
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Concepts.SpinorSampling.NativeRecords.SharedCopyPhases

/-- The chosen Q+1 roots resolve every actual exponent pair that can occur in Q supplied copies. -/
theorem actual_local_character (Q a b : ℕ) (ha : a ≤ Q) (hb : b ≤ Q) :
    (∑ k : Fin (Q+1),(1/(Q+1 : ℕ) : ℂ)*(rootPhase Q k)^a*star ((rootPhase Q k)^b))=
      if a=b then 1 else 0 := local_moment Q a b ha hb

/-- The same hidden phase at each address is retained across the full copy sequence. -/
theorem actual_shared_character {A : Type*} [Fintype A] [DecidableEq A]
    (Q : ℕ) (x y : Fin Q → A) :
    phaseMean Q (fun ω => (∏ j,rootPhase Q (ω (x j)))*star (∏ j,rootPhase Q (ω (y j))))=
      if (∀ a,multiplicity x a=multiplicity y a) then 1 else 0 := shared_copy_character Q x y

/-- Pointwise unit spinors produce normalized complete physical copy inputs through the existing source amplitude. -/
theorem original_copy_normalization {A : Type*} [Fintype A] [Nonempty A]
    (ψ : A → Bool → ℂ) (hψ : ∀ a,qubitMass (ψ a)=1)
    (Q : ℕ) (ω : A → Fin (Q+1)) : Normalized (originalSuppliedCopies ψ Q ω) :=
  originalSuppliedCopies_normalized ψ hψ Q ω

/-- The actual original suppliedSpinState density average keeps every address and spin coordinate while eliminating only unequal multiplicity blocks. -/
theorem original_complete_copy_density {A : Type*} [Fintype A] [DecidableEq A]
    (ψ : A → Bool → ℂ) (Q : ℕ) (x y : Fin Q → A × Bool) :
    phaseMean Q (fun ω => originalSuppliedCopies ψ Q ω x*star (originalSuppliedCopies ψ Q ω y))=
      (if (∀ a,multiplicity (fun j => (x j).1) a=multiplicity (fun j => (y j).1) a)
        then 1 else 0)*
      (∏ j,suppliedSpinState (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ) (x j).2 (x j).1)*
      star (∏ j,suppliedSpinState (real0 ψ) (imag0 ψ) (real1 ψ) (imag1 ψ) (y j).2 (y j).1) :=
  original_shared_phase_density_entry ψ Q x y

end QatlibTests.SCWFSharedCopyPhases
