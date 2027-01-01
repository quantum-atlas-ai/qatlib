/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.BackwardTest

@[expose] public section

/-!
# Use all-domain clustering to estimate complex matrix entries

Equation (24) controls Hermitian observables. Splitting each
contraction into its real and imaginary Hermitian parts costs at
most a factor of four for a pair of general local contractions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.ComplexTests

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.OutsideTest
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.BackwardTest

variable {N d : ℕ} {S T : Finset (Fin N)} {ψ : State (Bits N)}
    {p : Fin N ↪ (Fin d → ℤ)} {C v : ℝ} {A B : Matrix (Bits N) (Bits N) ℂ}

private def part (u : ℂ) (M : Matrix (Bits N) (Bits N) ℂ) := observable (u • M)

private theorem parts (M : Matrix (Bits N) (Bits N) ℂ) :
    part 1 M + Complex.I • part (-Complex.I) M = M := by
  ext x y
  simp [part,observable,Matrix.conjTranspose_apply,Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem part_norm {u : ℂ} (hu : ‖u‖ = 1) (ha : ‖A‖ ≤ 1) : ‖part u A‖ ≤ 1 := by
  rw [part,observable,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have h := norm_add_le (u • A) (u • A)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose,norm_smul,hu,one_mul] at h
  linarith

private theorem supported (hs : Supported S A) (u : ℂ) : Supported S (part u A) := by
  obtain ⟨X,rfl⟩ := hs
  refine ⟨observable (u • X),?_⟩
  ext i j
  simp only [part,observable,Matrix.conjTranspose_smul,lift_adjoint]
  simp only [Matrix.smul_apply,Matrix.add_apply,lift,Matrix.of_apply]
  split <;> simp

private theorem field (X Y : Matrix (Bits N) (Bits N) ℂ) :
    inner ℂ ψ (act (X + Complex.I • Y) ψ) =
      inner ℂ ψ (act X ψ) + Complex.I * inner ℂ ψ (act Y ψ) := by
  have he : act (X + Complex.I • Y) ψ = act X ψ + Complex.I • act Y ψ := by
    ext i
    simp [act,Matrix.add_mulVec,Matrix.smul_mulVec]
  rw [he,inner_add_right,inner_smul_right]

private theorem right (X Y : Matrix (Bits N) (Bits N) ℂ) :
    connectedCorrelation ψ X Y =
      connectedCorrelation ψ X (part 1 Y) +
      Complex.I * connectedCorrelation ψ X (part (-Complex.I) Y) := by
  conv_lhs => rw [← parts Y]
  simp only [connectedCorrelation,Matrix.mul_add,Matrix.mul_smul,field]
  ring

private theorem left (X Y : Matrix (Bits N) (Bits N) ℂ) :
    connectedCorrelation ψ X Y =
      connectedCorrelation ψ (part 1 X) Y +
      Complex.I * connectedCorrelation ψ (part (-Complex.I) X) Y := by
  conv_lhs => rw [← parts X]
  simp only [connectedCorrelation,Matrix.add_mul,Matrix.smul_mul,field]
  ring

/-- A matrix unit on either side need not itself be an observable.
The factor four accounts for the four Hermitian pairs tested. -/
theorem bound (hc : Clustering p C ψ) (hv : 0 ≤ v) (hd : Disjoint S T)
    (hg : ∀ i ∈ S, ∀ j ∈ T,
      v ≤ (LatticeSupport.manhattan (p j) (p i) : ℝ))
    (hs : Supported S A) (ht : Supported T B) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖connectedCorrelation ψ A B‖ ≤ 4 * Real.exp (-v / C) := by
  have hst : S ⊆ Tᶜ := fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hi)
  have hgap : Gap p S Tᶜ v := fun i hi j hj => hg i hi j (by simpa using hj)
  have test (u w : ℂ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
      ‖connectedCorrelation ψ (part u A) (part w B)‖ ≤ Real.exp (-v / C) := by
    have hX : (part u A).IsHermitian := hermitian _
    have hY : (part w B).IsHermitian := hermitian _
    have hh : Disjoint T Tᶜ := Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_compl.mp hj) hi
    obtain ⟨M,hM⟩ := as_exterior hh (supported ht w)
    have hi := hc S Tᶜ hst v hv hgap (part u A) (supported hs u) hX M (hM ▸ hY)
    rw [← hM] at hi
    apply hi.trans
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_of_le_one_left (norm_nonneg _) (part_norm hu ha)).trans (part_norm hw hb))
  have step (u : ℂ) (hu : ‖u‖ = 1) :
      ‖connectedCorrelation ψ (part u A) B‖ ≤ 2 * Real.exp (-v / C) := by
    rw [right,two_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul]
    exact add_le_add (test _ _ hu norm_one) (test _ _ hu (by simp))
  rw [left]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith [step 1 norm_one,step (-Complex.I) (by simp)]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.ComplexTests
