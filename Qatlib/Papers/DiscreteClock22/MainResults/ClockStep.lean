/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockTransport
public import Qatlib.Papers.DiscreteClock22.MainResults.ControlledPropagator
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary transport and one step of the discrete-clock simulation

The finite-difference operator of [DiscreteClock22] is conjugate to the
real sine diagonal in Eq. (94). A Fourier transform, the diagonal phase, and the inverse Fourier
transform implement its exact exponential.
The split step then applies the sector Hamiltonian followed by free clock
transport. The transport duration is signed so that it can express both
the convention in Eq. (51) and its inverse.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuditTeleport.TeleportCore

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N]

/-- Fourier conjugation of the real finite-difference spectrum. -/
noncomputable def clockGen (δ : ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  zmodQFTGateᴴ * Matrix.diagonal (fun k => (clockFreq δ k : ℂ)) * zmodQFTGate

/-- The free clock gate with the positive phase convention of Eq. (51). -/
noncomputable def clockFree (δ t : ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  zmodQFTGateᴴ * Matrix.diagonal
    (fun k => Complex.exp (Complex.I * ((t * clockFreq δ k : ℝ) : ℂ))) * zmodQFTGate

/-- The physical clock generator acts on each coordinate by the same
periodic centered difference as the source Hamiltonian. -/
theorem clock_gen_run {δ : ℝ} (hδ : δ ≠ 0) {ι : Type*}
    (ψ : ZMod N → ι → ℂ) (i : ι) :
    clockGen δ *ᵥ (fun j => ψ j i) = fun j => clockDiff δ ψ j i := by
  rw [clockGen, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hd (u : ZMod N → ℂ) : Matrix.diagonal (fun k => (clockFreq δ k : ℂ)) *ᵥ u =
      fun k => (clockFreq δ k : ℂ) * u k :=
    funext (Matrix.mulVec_diagonal _ u)
  rw [hd]
  change ApplyGate zmodQFTGateᴴ (fun k => (clockFreq δ k : ℂ) *
    ApplyGate zmodQFTGate (fun j => ψ j i) k) = _
  rw [applyGate_zmodQFTGate, applyGate_zmodQFTGate_conjTranspose, clock_qft_recon ψ i hδ]

open scoped Matrix.Norms.Operator in
/-- Fourier phases from any real frequency table implement the exponential
of its conjugated diagonal generator at the signed time. -/
theorem clock_phase_exp (w : ZMod N → ℝ) (t : ℝ) :
    zmodQFTGateᴴ * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((t * w k : ℝ) : ℂ))) * zmodQFTGate =
      HamiltonianEvolution (zmodQFTGateᴴ * Matrix.diagonal (fun k => (w k : ℂ)) * zmodQFTGate) (-t) := by
  let F : Matrix (ZMod N) (ZMod N) ℂ := zmodQFTGate
  have hF := zmodQFTGate_unitary (NeZero.pos N)
  have hFF : F * Fᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hF
  have hFF' : Fᴴ * F = 1 := Matrix.mem_unitaryGroup_iff'.mp hF
  let U : (Matrix (ZMod N) (ZMod N) ℂ)ˣ := ⟨Fᴴ, F, hFF', hFF⟩
  let D : Matrix (ZMod N) (ZMod N) ℂ := Matrix.diagonal (fun k => (w k : ℂ))
  let a : ℂ := -Complex.I * ((-t : ℝ) : ℂ)
  have hexp : NormedSpace.exp (Fᴴ * (a • D) * F) =
      Fᴴ * NormedSpace.exp (a • D) * F := by
    simpa [U] using Matrix.exp_units_conj U (a • D)
  change _ = NormedSpace.exp (a • (Fᴴ * D * F))
  have hs : a • (Fᴴ * D * F) = Fᴴ * (a • D) * F := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [hs, hexp]
  have hd : NormedSpace.exp (a • D) =
      Matrix.diagonal (fun k : ZMod N => Complex.exp (Complex.I * ((t * w k : ℝ) : ℂ))) := by
    dsimp only [D]
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    change Complex.exp (a * (w k : ℂ)) = _
    congr 1
    push_cast
    dsimp [a]
    push_cast
    ring
  rw [hd]

/-- The Fourier gate equals the actual matrix exponential of the symmetric
difference generator, with the sign in the source's Eq. (51). -/
theorem clock_free_exp (δ t : ℝ) :
    clockFree (N := N) δ t = HamiltonianEvolution (clockGen δ) (-t) :=
  clock_phase_exp (clockFreq δ) t

/-- The real Fourier diagonal makes the finite-difference generator Hermitian. -/
theorem clock_gen_herm (δ : ℝ) : (clockGen (N := N) δ).IsHermitian := by
  change (clockGen (N := N) δ)ᴴ = clockGen δ
  have h : star (fun k : ZMod N => (clockFreq δ k : ℂ)) = fun k => (clockFreq δ k : ℂ) := by
    funext k
    exact Complex.conj_ofReal _
  simp only [clockGen, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, h, Matrix.mul_assoc]

/-- Acting on a clock input realizes the evolution used in the transport
error theorem. -/
theorem clock_free_run (δ t : ℝ) (u : ZMod N → ℂ) :
    clockFree δ t *ᵥ u = clockEvolve δ t u := by
  rw [clockFree, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let f : ZMod N → ℂ := fun k => Complex.exp (Complex.I * ((t * clockFreq δ k : ℝ) : ℂ))
  have hd (v : ZMod N → ℂ) : Matrix.diagonal f *ᵥ v = fun k => f k * v k :=
    funext (Matrix.mulVec_diagonal f v)
  rw [hd]
  change ApplyGate zmodQFTGateᴴ (fun k => Complex.exp (Complex.I *
    ((t * clockFreq δ k : ℝ) : ℂ)) * ApplyGate zmodQFTGate u k) = _
  rw [applyGate_zmodQFTGate, applyGate_zmodQFTGate_conjTranspose, clockEvolve]

/-- One split step evolves each system sector, then acts on the clock. -/
noncomputable def clockStep {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ZMod N → Matrix ι ι ℂ) (τ δ t : ℝ) : Matrix (ι × ZMod N) (ι × ZMod N) ℂ :=
  TensorGate (1 : Matrix ι ι ℂ) (clockFree δ t) *
    HamiltonianEvolution (Matrix.blockDiagonal H) τ

/-- Every split step is unitary for sectorwise Hermitian Hamiltonians. -/
theorem clock_step_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) (τ δ t : ℝ) :
    clockStep H τ δ t ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ := by
  have hh : (Matrix.blockDiagonal H).IsHermitian := by
    change (Matrix.blockDiagonal H)ᴴ = Matrix.blockDiagonal H
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun j => (hH j).eq)
  rw [clockStep, clock_free_exp]
  exact mul_mem (tensorGate_unitary (Submonoid.one_mem _)
    (hamiltonianEvolution_unitary (clock_gen_herm δ) _))
    (hamiltonianEvolution_unitary hh _)

/-- The physical factorization gives sector evolution followed by the
same cyclic Fourier transport on every system coordinate. -/
theorem clock_step_run {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ZMod N → Matrix ι ι ℂ) (τ δ t : ℝ)
    (u : ZMod N → ι → ℂ) (j : ZMod N) (i : ι) :
    (clockStep H τ δ t *ᵥ (fun z => u z.2 z.1)) (i, j) =
      clockEvolve δ t (fun s => clockControl (fun r => HamiltonianEvolution (H r) τ) u s i) j := by
  rw [clockStep, ← Matrix.mulVec_mulVec, ← clock_free_run δ t]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply]
  rw [Fintype.sum_eq_single i]
  · simp only [Matrix.one_apply_eq, one_mul]
    refine Finset.sum_congr rfl fun x _ => congrArg (fun b => clockFree δ t j x * b) ?_
    have h := clock_sector_run H τ u x i
    simpa only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using h
  · intro k hk
    simp [Ne.symm hk]

end Qatlib.Papers.DiscreteClock22.MainResults
