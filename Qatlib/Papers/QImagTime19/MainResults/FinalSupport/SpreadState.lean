/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.LabelLayout
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact preservation of the exceptional marginal

Use the positive square root of the target marginal and a
product basis encoding on other physical sites. The resulting
vector lives on the original register, is normalized, and keeps the
entire exceptional marginal, including all its coherences.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open RegisterAlignment
open scoped ComplexOrder MatrixOrder

namespace Encoding

variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J]

/-- The trace of a reduced amplitude matrix is the original squared norm. -/
theorem reduced_trace (e : I ≃ D × J) (ψ : State I) :
    (reduced (amplitude e ψ)).trace = ((‖ψ‖^2:ℝ):ℂ) := by
  rw [reduced,Matrix.trace_mul_comm,← inner_trace,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

omit [Fintype I] in
/-- The sum of the squared matrix entries, expressed by the trace
that will be unchanged under an isometric encoding. -/
theorem mass (X : Matrix D J ℂ) :
    (X * Xᴴ).trace = ((∑ d, ∑ y, ‖X d y‖^2 : ℝ) : ℂ) := by
  let e := Equiv.refl (D × J)
  have h := reduced_trace e (state e X)
  rw [amplitude_state,reduced,state_norm_sq] at h
  exact h

/-- Changing the right-hand register by an isometry preserves mass. -/
theorem isometric_mass (X : Matrix D J ℂ) [DecidableEq J]
    {Y : Matrix J I ℂ} (hy : Y * Yᴴ = 1) :
    ∑ d, ∑ i, ‖(X * Y) d i‖^2 = ∑ d, ∑ j, ‖X d j‖^2 := by
  have he : (X * Y * (X * Y)ᴴ).trace = (X * Xᴴ).trace := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Y,hy,Matrix.one_mul]
  rw [mass,mass] at he
  exact_mod_cast he

variable {N t : ℕ} (E : Finset (Fin N))

/-- Unselected physical coordinates, retaining their actual site labels. -/
abbrev Rest := {i : Fin N // i ∉ E}

/-- Put the exceptional sites first in the amplitude matrix. -/
def cut : Bits N ≃ (E → Bool) × (Rest E → Bool) :=
  (splitSites E).trans (Equiv.prodComm _ _)

/-- The canonical square matrix of the purification. -/
def root (ψ : State (Bits N)) := CFC.sqrt (marginal E ψ)

theorem root_square (ψ : State (Bits N)) : root E ψ * (root E ψ)ᴴ = marginal E ψ := by
  have hh : (root E ψ)ᴴ = root E ψ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  rw [hh]
  apply CFC.sqrt_mul_sqrt_self
  rw [marginal_eq]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).nonneg

variable (a : Fin N → State Bool) (f : Option ↥E × Fin t ↪ Rest E)

/-- The state obtained by encoding a purification in the remaining wires. -/
def encode (X : Matrix (E → Bool) (E → Bool) ℂ) : State (Bits N) :=
  state (cut E) (X * code (fun i : Rest E => a i) (layout f))

/-- Each computational-basis amplitude is a sum over the physical strings
for all labels and all repetitions. -/
theorem encode_entry (X : Matrix (E → Bool) (E → Bool) ℂ) (x : Bits N) :
    amp (encode E a f X) x =
      ∑ j, (X * spread t (E → Bool)) (fun i => x i) j *
        word (fun i : Rest E => a i) (layout f j) (fun i => x i) := by
  rw [encode,code,← Matrix.mul_assoc]
  rfl

theorem exact_marginal {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (ha : ∀ i, ‖a i‖ = 1)
    (ht : 0 < t) :
    let χ := encode E a f (root E ψ)
    ‖χ‖ = 1 ∧ marginal E χ = marginal E ψ := by
  intro χ
  have he : marginal E χ = marginal E ψ := by
    rw [marginal_eq]
    change reduced (amplitude (cut E) (state (cut E) _)) = _
    rw [amplitude_state,reduced,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (code _ (layout f)),
      coisometry (fun i : Rest E => ha i) ht (layout f),Matrix.one_mul,root_square]
  refine ⟨?_,he⟩
  rw [marginal_eq,marginal_eq] at he
  have hh := congrArg Matrix.trace he
  rw [reduced_trace,trace_one _ hψ] at hh
  have hg : ‖χ‖^2 = 1 := by exact_mod_cast hh
  nlinarith only [hg,norm_nonneg χ]

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
