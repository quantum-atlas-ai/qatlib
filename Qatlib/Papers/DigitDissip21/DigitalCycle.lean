/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Instruments.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.Dynamics.Thermal.GibbsMetropolis.RationalBath.DiagonalMetropolisKernel
public import Qatlib.Concepts.Dynamics.Thermal.QuantumGibbs.DetailedBalance.QuantumDetailedBalanceFixedPointQuan
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.SzegedySpectral
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A digital dissipative cycle from a reset bath

[MetcalfEtAl2021DigitalDissipation], Eqs. (4)–(5) and (9)–(14), in
[arXiv:2103.03207v1](https://arxiv.org/abs/2103.03207v1).

A bath reset and a randomized preparation supply a diagonal bath distribution.
The digital gate sequence is represented by its joint unitary. Discarding
the bath induces a channel whose Kraus operators are weighted blocks of the
unitary. The Gibbs fixed-point theorem uses quantum detailed balance of the
full sweep.
-/

@[expose] public section

namespace Qatlib.Papers.DigitDissip21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.QuantumGibbs.DetailedBalance
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Concepts.WalkSearch.Spectral
open scoped BigOperators Matrix ComplexOrder

variable {D B : ℕ}

/-- The matrix block conditioned on the final and initial bath basis indices. -/
def bathBlock (W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ) (a b : Fin B) : Operator D :=
  fun i j => W (i, a) (j, b)

/-- The Kraus operator for initial bath draw `b` and discarded bath index `a`. -/
noncomputable def bathKraus (W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ)
    (bath : FinDist (Fin B)) (ab : Fin B × Fin B) : Operator D :=
  ((Real.sqrt (bath.prob ab.2) : ℝ) : ℂ) • bathBlock W ab.1 ab.2

/-- For a fixed initial bath label, unitarity normalizes the outgoing blocks. -/
theorem bath_block_complete {W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin D × Fin B) ℂ) (b : Fin B) :
    (∑ a : Fin B, (bathBlock W a b)ᴴ * bathBlock W a b) = 1 := by
  have hu := (Matrix.mem_unitaryGroup_iff').mp hW
  rw [Matrix.star_eq_conjTranspose] at hu
  ext i j
  have hij := congrArg (fun M : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ => M (i, b) (j, b)) hu
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq, and_true] at hij
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bathBlock, Matrix.one_apply]
  rw [Finset.sum_comm]
  exact hij

private theorem bath_kraus_weight (W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ)
    (bath : FinDist (Fin B)) (a b : Fin B) :
    (bathKraus W bath (a, b))ᴴ * bathKraus W bath (a, b) =
      (bath.prob b : ℂ) • ((bathBlock W a b)ᴴ * bathBlock W a b) := by
  have hs : ((Real.sqrt (bath.prob b) : ℂ) * (Real.sqrt (bath.prob b) : ℂ)) = (bath.prob b : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (bath.nonneg b)
  rw [bathKraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, hs]

/-- The reset-and-discard Kraus operators form a trace-preserving family. -/
theorem bath_kraus_complete {W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin D × Fin B) ℂ) (bath : FinDist (Fin B)) :
    (∑ ab : Fin B × Fin B, (bathKraus W bath ab)ᴴ * bathKraus W bath ab) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [bath_kraus_weight, ← Finset.smul_sum, bath_block_complete hW]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, bath.sum_one, Complex.ofReal_one, one_smul]

/-- One digitized interaction after resetting and preparing a diagonal bath. -/
noncomputable def digitalCycle (W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin D × Fin B) ℂ) (bath : FinDist (Fin B)) : QuantumChannel D D :=
  (Instrument.ofKraus (bathKraus W bath) (bath_kraus_complete hW bath)).forget

/-- The output is the unnormalized Kraus-branch sum with the bath record discarded. -/
theorem digital_cycle_apply (W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin D × Fin B) ℂ) (bath : FinDist (Fin B)) (ρ : Operator D) :
    (digitalCycle W hW bath).map ρ =
      ∑ ab : Fin B × Fin B, bathKraus W bath ab * ρ * (bathKraus W bath ab)ᴴ := by
  simp [digitalCycle]

/-- Reset and diagonal preparation followed by interaction and discard give Eq. (4). -/
theorem digital_cycle_eq_partial_trace (W : Matrix (Fin D × Fin B) (Fin D × Fin B) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin D × Fin B) ℂ) (bath : FinDist (Fin B)) (ρ : Operator D) :
    (digitalCycle W hW bath).map ρ =
      PartialTrace (W * TensorGate ρ (Matrix.diagonal fun b => (bath.prob b : ℂ)) * Wᴴ) := by
  ext i j
  simp only [digital_cycle_apply, PartialTrace, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, bathKraus, bathBlock, Matrix.smul_apply,
    smul_eq_mul, TensorGate, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have hdiag :
      (∑ c : Fin B, W (i, a) (l, c) * (ρ l k * if c = b then (bath.prob c : ℂ) else 0)) =
        W (i, a) (l, b) * (ρ l k * (bath.prob b : ℂ)) := by
    simp [mul_ite]
  rw [hdiag]
  have hs : ((Real.sqrt (bath.prob b) : ℂ) * (Real.sqrt (bath.prob b) : ℂ)) = (bath.prob b : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (bath.nonneg b)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (bath.prob b) : ℂ) * (Real.sqrt (bath.prob b) : ℂ)) *
        (W (i, a) (l, b) * ρ l k * (starRingEnd ℂ) (W (j, a) (k, b))) := by ring
    _ = _ := by rw [hs]; ring

/-- Compose one sweep of digital cycles in chronological order. -/
noncomputable def sweep (D : ℕ) : List (QuantumChannel D D) → QuantumChannel D D
  | [] => QuantumChannel.id D
  | C :: rest => (sweep D rest).comp C

/-- Quantum detailed balance of the composed sweep fixes the Gibbs density in the energy basis. -/
theorem sweep_fixes_gibbs (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ)
    (cycles : List (QuantumChannel D D))
    (hDB : QuantumDetailedBalance (sweep D cycles).map (diagonalGibbsDensity D hD E β)) :
    (sweep D cycles).map (diagonalGibbsDensity D hD E β) = diagonalGibbsDensity D hD E β :=
  quantumDetailedBalanceFixedPoint D (sweep D cycles) _
    (diagonal_gibbs_weight_density D hD E β).2.2 hDB

/-- A contact cycle can exchange the system with a freshly prepared Gibbs bath of equal
dimension. -/
noncomputable def thermalSwapCycle (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    QuantumChannel D D :=
  digitalCycle SwapGate swapGate_unitary (diagonalGibbsDist D hD E β)

/-- The swap cycle replaces the input by the thermal bath state, preserving its trace. -/
theorem thermal_swap_cycle_apply (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) (ρ : Operator D) :
    (thermalSwapCycle hD E β).map ρ = Matrix.trace ρ • diagonalGibbsDensity D hD E β := by
  rw [thermalSwapCycle, digital_cycle_eq_partial_trace, swapGate_hermitian]
  ext i j
  unfold PartialTrace
  simp_rw [swapGate_mul_mul_swapGate]
  change (∑ a : Fin D, ρ a a * (diagonalGibbsDensity D hD E β) i j) = _
  rw [← Finset.sum_mul]
  rfl

/-- A replacement channel whose output is a prescribed density operator obeys quantum detailed
balance for that density. -/
theorem replacement_detailed_balance (C : QuantumChannel D D) {σ : Operator D}
    (hσ : IsDensityOperator σ) (hMap : ∀ ρ : Operator D, C.map ρ = Matrix.trace ρ • σ) :
    QuantumDetailedBalance C.map σ := by
  intro ρ φ
  have hSandwich (X : Operator D) :
      Matrix.trace (densSqrt σ * X * densSqrt σ) = Matrix.trace (σ * X) := by
    rw [Matrix.trace_mul_cycle, densSqrt_mul_self σ hσ]
  have hStar : star (Matrix.trace (σ * ρ)) = Matrix.trace (ρᴴ * σ) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσ.1.isHermitian.eq]
  rw [hMap, hMap, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, hSandwich, hSandwich, smul_eq_mul, smul_eq_mul,
    hStar, hσ.1.isHermitian.eq, mul_comm]

/-- The thermal swap is a concrete digital cycle satisfying quantum detailed balance. -/
theorem thermal_swap_cycle_detailed_balance (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ) :
    QuantumDetailedBalance (thermalSwapCycle hD E β).map (diagonalGibbsDensity D hD E β) :=
  replacement_detailed_balance _ (diagonal_gibbs_weight_density D hD E β).2.2
    (thermal_swap_cycle_apply hD E β)

end Qatlib.Papers.DigitDissip21
