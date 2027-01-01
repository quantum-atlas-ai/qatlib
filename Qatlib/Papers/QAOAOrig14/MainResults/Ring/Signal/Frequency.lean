/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Grid
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Alternating Fourier weights on an even ring

Absorbing the alternating sign in the Fourier character keeps the
zero of the transfer polynomial at the usual cosine grid. A cyclic
shift of an input contributes the inverse signed phase.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real

variable {N : ℕ} [NeZero N]

/-- The kth Nth root of unity with positive Fourier sign. -/
def root (k : Fin N) := wave (2*theta k)

omit [NeZero N] in
/-- Every root is a power of the same primitive root. -/
theorem root_eq (k : Fin N) :
    root k = Complex.exp (2*π*Complex.I/N) ^ k.val := by
  rw [root,wave,theta,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Orthogonality of the Fourier characters uses distinct roots. -/
theorem root_inj : Function.Injective (root (N := N)) := by
  intro j k h
  rw [root_eq,root_eq] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp N NeZero.out).pow_inj j.isLt k.isLt h)

/-- Every character closes after a complete turn. -/
theorem root_pow (k : Fin N) : root k ^ N = 1 := by
  rw [root_eq,← pow_mul,Nat.mul_comm, pow_mul,(Complex.isPrimitiveRoot_exp N NeZero.out).pow_eq_one,
    one_pow]

omit [NeZero N] in
/-- The two indices in the Fourier matrix are interchangeable. -/
theorem root_swap (k j : Fin N) : root k ^ j.val = root j ^ k.val := by
  rw [root_eq,root_eq,← pow_mul,← pow_mul,Nat.mul_comm]

/-- Alternating Fourier coefficient for a single site. -/
def weight (k j : Fin N) := (-root k)^j.val

/-- The cyclic successor multiplies the alternating coefficient by
one fixed factor, including at the closing edge. -/
theorem weight_succ (hN : Even N) (k j : Fin N) :
    weight k (j+1) = weight k j * (-root k) := by
  have hn : 1 < N := by
    have hp := NeZero.pos N
    rw [Nat.even_iff] at hN
    omega
  rw [weight,weight,← pow_succ,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hn]
  by_cases h : j.val+1 = N
  · rw [h,Nat.mod_self,pow_zero,Even.neg_pow hN,root_pow]
  · rw [Nat.mod_eq_of_lt (show j.val+1 < N by omega)]

/-- Fourier transform of a cyclic shift, valid across the wrap. -/
theorem shift (hN : Even N) (k : Fin N) (a : Fin N → ℂ) :
    (∑ j, weight k j * a (j+1)) =
      -wave (-(2*theta k)) * ∑ j, weight k j * a j := by
  have hm : wave (-(2*theta k)) * root k = 1 := by
    rw [root,← wave_add,neg_add_cancel,wave]
    simp
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
  change _ = -wave (-(2*theta k)) * (weight k (j+1) * a (j+1))
  rw [weight_succ hN]
  linear_combination -(weight k j * a (j+1)) * hm

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
