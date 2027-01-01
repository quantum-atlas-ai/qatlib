/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DarkState
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative effect of an orthogonal ancilla component

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

/-- Two data vectors on orthogonal Hadamard states have exactly additive mass. -/
theorem perpendicular_mass (v w : QState I) :
    total (joint (coin (1/2)) v + joint Minus w) = total v + total w := by
  let A := TensorGate Hadamard (1 : Matrix I I ℂ)
  have hu : A ∈ unitaryGroup (Bool × I) ℂ := tensorGate_unitary hadamard_unitary (one_mem _)
  have he (b : Bool) (x : QState I) :
      A *ᵥ TensorState (Ket b) x = joint (ApplyGate Hadamard (Ket b)) x := by
    change ApplyGate _ _ = _
    rw [show A = TensorGate Hadamard (1 : Matrix I I ℂ) from rfl,applyGate_tensorGate]
    simp only [ApplyGate,one_mulVec]
    rfl
  rw [← tilt_input,half_tilt,← applyGate_hadamard_ket_true,← he,← he,← mulVec_add,preserved hu]
  simp [total,Fintype.sum_prod_type,TensorState,Ket,add_comm]

omit [Fintype I] [DecidableEq I] in
/-- Scalars can be placed on the data vector of a product. -/
theorem shift_scalar (a : QState Bool) (z : ℂ) (v : QState I) :
    z • joint a v = joint a (z • v) := by
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,joint]
  ring

/-- A normalized coherent perturbation of the intended input, with opposite
ancilla and data fixed to i on the perturbed component. -/
def noisy (ψ : QState I) (i : I) (r : ℝ) :=
  (Real.sqrt (1-r) : ℂ) • joint (coin (1/2)) ψ + (Real.sqrt r : ℂ) • dark i

/-- r is exactly the probability weight of the perturbation. -/
theorem noisy_unit (h : Normalized ψ) (i : I) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Normalized (noisy ψ i r) := by
  have hk : total (Ket i) = 1 := normalized_ket i
  have hh : total ψ = 1 := h
  change total _ = 1
  rw [noisy,dark,shift_scalar,shift_scalar,perpendicular_mass,scale,scale,
    Real.sq_sqrt hr.1,Real.sq_sqrt (sub_nonneg.mpr hr.2),hk,hh]
  ring

omit [Fintype I] in
/-- Perturbed vectors in the counterexample can be arbitrarily close to the
prescribed input in amplitude, in its very same four-dimensional carrier for I=Bool. -/
theorem near (ψ : QState I) (i : I) :
    Filter.Tendsto (noisy ψ i) (nhds 0) (nhds (joint (coin (1/2)) ψ)) := by
  have ha : Continuous (noisy ψ i) := by unfold noisy; fun_prop
  have he := ha.tendsto 0
  simpa [noisy] using he

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
