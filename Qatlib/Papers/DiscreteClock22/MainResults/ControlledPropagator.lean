/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockControlError
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.HamiltonianSim.HermitianEvolutionLipschitzGily
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# The controlled Hamiltonian propagator on a clock Gaussian

For [DiscreteClock22], Lemma 7, the exponent of a clock-controlled
Hamiltonian can be evaluated in each sector. The approximation by the
central Hamiltonian then has a near-window error proportional to the time
and an out-of-window error weighted by the Gaussian tail mass.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QsvtCore.HamiltonianSim (hermitianEvolutionLipschitz_answer)
open scoped BigOperators

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
/-- The joint propagator of the block-diagonal clock Hamiltonian is the
block-diagonal matrix of the individual system propagators. -/
theorem clock_sector_exp (H : ZMod N → Matrix ι ι ℂ) (t : ℝ) :
    HamiltonianEvolution (Matrix.blockDiagonal H) t =
      Matrix.blockDiagonal (fun j => HamiltonianEvolution (H j) t) := by
  unfold HamiltonianEvolution
  rw [← Matrix.blockDiagonal_smul, Matrix.exp_blockDiagonal]
  congr 1
  ext j : 1
  exact Pi.coe_exp (fun j => (-Complex.I * (t : ℂ)) • H j) j

/-- Applying the physical block propagator to a joint state is equivalent
to applying the time-indexed propagator within every clock sector. -/
theorem clock_sector_run (H : ZMod N → Matrix ι ι ℂ) (t : ℝ)
    (u : ZMod N → ι → ℂ) (j : ZMod N) (i : ι) :
    (HamiltonianEvolution (Matrix.blockDiagonal H) t *ᵥ (fun z => u z.2 z.1)) (i, j) =
      clockControl (fun s => HamiltonianEvolution (H s) t) u j i := by
  rw [clock_sector_exp]
  simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, clockControl]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_eq_single j]
  · simp
  · intro s hs
    simp [Ne.symm hs]

open scoped Matrix.Norms.L2Operator in
/-- Finite form of the window estimate of [DiscreteClock22], Lemma 7 for
the actual joint exponential. The Hamiltonian distances inside and outside
the window are `a` and `b`; the outside contribution uses the exact tail mass. -/
theorem clock_exp_window (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (t : ℝ) (ψ : ι → ℂ) (δ σ : ℝ) (c : ZMod N) (S : Finset (ZMod N))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnear : ∀ j ∈ S, ‖H j - H c‖ ≤ a) (hfar : ∀ j ∉ S, ‖H j - H c‖ ≤ b) :
    ‖clockState (fun j i =>
      (HamiltonianEvolution (Matrix.blockDiagonal H) t *ᵥ
        (fun z => gaussState δ σ c z.2 * ψ z.1)) (i, j) -
      gaussState δ σ c j * (HamiltonianEvolution (H c) t *ᵥ ψ) i)‖ ^ 2 ≤
      ((|t| * a) ^ 2 + (∑ j ∈ Sᶜ, Complex.normSq (gaussState δ σ c j)) *
        (|t| * b) ^ 2) * ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  have hpair (j : ZMod N) :=
    hermitianEvolutionLipschitz_answer ι (H j) (H c) (hH j) (hH c) t
  have hr (j : ZMod N) (i : ι) :
      (HamiltonianEvolution (Matrix.blockDiagonal H) t *ᵥ
        (fun z => gaussState δ σ c z.2 * ψ z.1)) (i, j) =
        clockControl (fun j => HamiltonianEvolution (H j) t) (fun j => gaussState δ σ c j • ψ) j i :=
    clock_sector_run H t (fun j => gaussState δ σ c j • ψ) j i
  simp_rw [hr]
  exact gauss_ctrl_window (fun j => HamiltonianEvolution (H j) t) ψ δ σ c S
    (mul_nonneg (abs_nonneg _) ha) (mul_nonneg (abs_nonneg _) hb)
    (fun j hj => (hpair j).trans (mul_le_mul_of_nonneg_left (hnear j hj) (abs_nonneg _)))
    (fun j hj => (hpair j).trans (mul_le_mul_of_nonneg_left (hfar j hj) (abs_nonneg _)))

end Qatlib.Papers.DiscreteClock22.MainResults
