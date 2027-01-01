/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatExpansion
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainPositive
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The shifted weight matrix and its positive gap

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- Diagonal problem matrix on the normalized Hamming basis. -/
def problem (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  diagonal fun i => cost n i.val

/-- The diagonal entries are real. -/
theorem self (n : ℕ) : (problem n).IsHermitian := Matrix.isHermitian_diagonal _

/-- Subtract the common diagonal of the transverse operator. -/
def chain (n : ℕ) (t : ℝ) := problem n + (-2*t) • spinSx n

/-- The chain is Hermitian for every real strength. -/
theorem hermitian (n : ℕ) (t : ℝ) : (chain n t).IsHermitian :=
  (self n).add ((spinSx_isHermitian n).smul (by simp [IsSelfAdjoint]))

/-- The ordered difference of the two lowest energies. -/
def gap (n : ℕ) (t : ℝ) := lowTwoGapD (chain n t) (hermitian n t)

/-- The chain and the positively scaled driver coincide away from the diagonal. -/
theorem off {i j : Fin (n+1)} (hij : i ≠ j) :
    chain n t i j = 2*t*unitDriver n i j := by
  simp only [chain,problem,unitDriver,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    diagonal_apply_ne _ hij,one_apply_ne hij,smul_eq_mul]
  ring

/-- The zero-weight basis state strictly minimizes the diagonal. -/
theorem sole (hn : 1 ≤ n) (i : Fin (n+1)) (hi : i ≠ 0) : cost n 0 < cost n i.val := by
  rw [cost_zero]
  exact zero_lt_one.trans_le (optimum hn (Nat.pos_of_ne_zero fun h => hi (Fin.ext h)))

/-- Even at zero field, the low state is unique and separated. -/
theorem gap_pos (hn : 0 < n) (ht : 0 ≤ t) : 0 < gap n t := by
  rcases ht.eq_or_lt with h|ht
  · subst t
    exact diagonal_positive (hermitian n 0) (by rw [Fintype.card_fin];omega)
      (fun i => cost n i.val) (by simp [chain,problem]) 0 (sole hn)
  refine chain_positive (hermitian n t) hn ?_ ?_
  · intro i j hij
    rw [off hij]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (driver_off n i j hij)
  intro i
  have hij : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [off hij]
  exact mul_neg_of_pos_of_neg (by positivity) (driver_step i)

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
