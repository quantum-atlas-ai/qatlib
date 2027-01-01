/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.LocalOverlap
public import Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Local input and output of a physical QITE update

A supported Hamiltonian is uniquely determined by one diagonal
environment block. All choices of the environment label give the
same domain operator. The gate for Eq. (32) of arXiv:1901.07653v3
is then a function of that operator, the time step, and the measured
domain density matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

universe u
variable {ι E D : Type u} [Fintype ι] [Fintype E] [Fintype D]

/-- Read one diagonal environment block. This recovers the domain
Hamiltonian exactly when the original term is supported there. -/
def domainBlock (e : ι ≃ E × D) (a : E) (A : Matrix ι ι ℂ) : Matrix D D ℂ :=
  A.submatrix (fun i => e.symm (a,i)) (fun i => e.symm (a,i))

omit [Fintype ι] [Fintype E] [Fintype D] in
/-- The extracted domain operator does not depend on the environment
label for supported terms. -/
theorem block_lift [DecidableEq E] (e : ι ≃ E × D) (a : E) (X : Matrix D D ℂ) :
    domainBlock e a (lift e X) = X := by
  ext i j
  simp [domainBlock, lift]

omit [Fintype E] in
/-- The physical compression cannot increase the operator norm. -/
theorem block_norm [DecidableEq ι] [DecidableEq D] [Nonempty D]
    (e : ι ≃ E × D) (a : E) (A : Matrix ι ι ℂ) :
    ‖domainBlock e a A‖ ≤ ‖A‖ := by
  let f : D → ι := fun i => e.symm (a,i)
  let B := (1 : Matrix ι ι ℂ).submatrix id f
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (e.symm.injective h)
  have hi : Bᴴ * B = 1 := Matrix.submatrix_one_id_right_isometry hf
  have hb : ‖B‖ = 1 := by
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self B
    rw [hi, norm_one] at hn
    nlinarith [norm_nonneg B]
  have he : Bᴴ * A * B = domainBlock e a A := by
    have h₁ : Bᴴ * A = A.submatrix f id := by
      rw [show Bᴴ = (1 : Matrix ι ι ℂ).submatrix f id from by
        rw [show B = (1 : Matrix ι ι ℂ).submatrix id f from rfl, Matrix.conjTranspose_submatrix,
          Matrix.conjTranspose_one]]
      exact Matrix.one_submatrix_mul f (Equiv.refl ι) A
    rw [h₁]
    exact Matrix.mul_submatrix_one (Equiv.refl ι) f _
  rw [← he]
  have hu := (Matrix.l2_opNorm_mul (Bᴴ*A) B).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Bᴴ A) (norm_nonneg B))
  rwa [Matrix.l2_opNorm_conjTranspose, hb, one_mul, mul_one] at hu

variable {N : ℕ}

/-- Domain matrix extracted on a specified set of physical wires. -/
def localTerm (T : Finset (Fin N)) (H : Matrix (Bits N) (Bits N) ℂ) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  domainBlock (splitSites T) (fun _ => false) H

/-- A term on `S` can be recovered from the domain data on any
superset `T`. This justifies using the block in the larger search region. -/
theorem recover {S T : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ}
    (hs : Supported S H) (hst : S ⊆ T) :
    lift (splitSites T) (localTerm T H) = H := by
  obtain ⟨X, rfl⟩ := enlarge hst hs
  rw [localTerm, block_lift]

/-- The data used for gate selection is exactly the marginal on the
chosen sites. -/
theorem domain_density (T : Finset (Fin N)) (ψ : State (Bits N)) :
    density (splitSites T) ψ = LatticeSupport.marginal T ψ := by
  rw [LatticeSupport.marginal_eq]
  rfl

/-- One gate on the original register controlled only by the selected
domain operator, time step, and domain matrix. -/
def update (T : Finset (Fin N)) (A : Matrix (T → Bool) (T → Bool) ℂ) (τ : ℝ)
    (ρ : Matrix (T → Bool) (T → Bool) ℂ) : Matrix (Bits N) (Bits N) ℂ :=
  lift (splitSites T) (gate A τ ρ).val

/-- The rule always returns a unitary on the requested physical sites,
including for a rank-deficient or noisy input matrix. -/
theorem update_local (T : Finset (Fin N)) (A : Matrix (T → Bool) (T → Bool) ℂ)
    (τ : ℝ) (ρ : Matrix (T → Bool) (T → Bool) ℂ) :
    LocalUnitary (splitSites T) (update T A τ ρ) ∧
    update T A τ ρ ∈ Matrix.unitaryGroup (Bits N) ℂ :=
  ⟨⟨_, (gate A τ ρ).property, rfl⟩, lift_unitary _ (gate A τ ρ).property⟩

open CorrelationStep LatticeSupport

/-- The specified local gate attains the original one-step state bound.
It is chosen from the input marginal on the update sites, while the
outside marginal is used only in the existence proof. -/
theorem step {d : ℕ} {p : Fin N ↪ (Fin d → ℤ)}
    {C τ v : ℝ} {ψ : State (Bits N)} {S : Finset (Fin N)}
    {H : Matrix (Bits N) (Bits N) ℂ}
    (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v) :
    let T := neighborhood p S v
    let U := update T (localTerm T H) τ (marginal T ψ)
    LocalUnitary (splitSites T) U ∧ U ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖imaginaryStep H τ ψ - act U ψ‖ ≤ 2 * Real.sqrt 2 * Real.exp (-v / (2*C)) := by
  intro T U
  obtain ⟨hl, hu⟩ := update_local T (localTerm T H) τ (marginal T ψ)
  obtain ⟨V, hl', _, he⟩ := CorrelationStep.step hψ hc hs hH ht hv
  have h := optimal (splitSites T) (localTerm T H) τ hψ hl'
  rw [recover hs (subset_neighborhood p S hv), domain_density] at h
  exact ⟨hl, hu, h.trans he⟩

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
