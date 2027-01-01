/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ElementaryBudget
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.StepBound
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.InitialField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact evolution with an arbitrary Hadamard-diagonal driver and zero terminal cost

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator
open Set Filter
variable {n r k b : ℕ} {T δ ε a s t : ℝ}


namespace Driver

variable {h f : Reg n → ℝ}

open Qatlib.Concepts.LchsSimulation.TimeOrdered (orderedEvolution_constant_hamiltonian)

/-- The schedule with a vanishing final Hamiltonian is a reparametrized
constant generator. -/
theorem reparametrize {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    orderedEvolution (fun u : ℝ => Complex.I • ((1-u) • A)) 0 1 =
      HamiltonianEvolution A (1/2) := by
  let F := fun t : ℝ => Complex.I • ((1-t) • A)
  let u := orderedEvolution (fun _ => Complex.I • A) 0
  let c := fun t : ℝ => t-t^2/2
  have hc : Continuous F :=
    (continuous_const.sub continuous_id |>.smul continuous_const).const_smul Complex.I
  have hd (t : ℝ) : HasDerivAt (fun t => u (c t)) (-(F t * u (c t))) t := by
    have he : HasDerivAt c (1-t) t := by
      refine ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv ?_
      ring
    have hu : HasDerivAt u (-(Complex.I • A * u (c t))) (c t) :=
      orderedEvolution_hasDerivAt _ continuous_const _ _
    apply (hu.scomp t he).congr_deriv
    rw [smul_neg,← smul_mul_assoc,smul_comm]
  have hy : orderedEvolution F 0 = fun t => u (c t) := by
    apply ordered_matrix_ode_unique F hc _ _ 0
    · simp [c,u]
    · exact fun t => orderedEvolution_hasDerivAt _ hc 0 t
    · exact hd
  change orderedEvolution F 0 1 = _
  rw [hy]
  exact (orderedEvolution_constant_hamiltonian A 0 (c 1)).trans (by norm_num [c])

/-- The entire affine evolution in one unit of physical time. -/
theorem exact_zero (h : Reg n → ℝ) :
    Gates.target h 0 1 = HamiltonianEvolution (initialHamiltonian h) (1/2) := by
  simpa [Gates.target,costHamiltonian,initialHamiltonian] using reparametrize (initialHamiltonian h)

/-- The Hadamard conjugate of a real diagonal is Hermitian. -/
theorem self (h : Reg n → ℝ) : (initialHamiltonian h).IsHermitian := by
  have he : (HadamardN n)ᴴ = HadamardN n := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (hadamardN_unitary n)
    rw [Matrix.star_eq_conjTranspose] at hu
    exact calc
      _ = (HadamardN n)ᴴ * (HadamardN n * HadamardN n) := by rw [Hamming.walsh,mul_one]
      _ = _ := by rw [← mul_assoc,hu,one_mul]
  unfold initialHamiltonian Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,he,(Gates.self h).eq,mul_assoc]

/-- Diagonal form of the driver exponential, with the full scalar phase. -/
theorem walsh (h : Reg n → ℝ) (t : ℝ) :
    HamiltonianEvolution (initialHamiltonian h) t =
      HadamardN n * HamiltonianEvolution (costHamiltonian h) t * HadamardN n := by
  let W : (Matrix (Reg n) (Reg n) ℂ)ˣ :=
    ⟨HadamardN n,HadamardN n,Hamming.walsh n,Hamming.walsh n⟩
  unfold initialHamiltonian HamiltonianEvolution
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  exact Matrix.exp_units_conj W _

end Driver

end Qatlib.Papers.AdiabPower02.MainResults.Physical
