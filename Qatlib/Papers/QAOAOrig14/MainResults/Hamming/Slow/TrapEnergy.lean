/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapKinetic
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapPenalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact auxiliary right-well energy
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent QuantumSpike
open Finset Matrix Real Set
variable {n : ℕ} {s p D : ℝ}

/-- Diagonal term of the auxiliary right-well Hamiltonian. -/
def rightCost (n : ℕ) := diagonal (fun i : Fin (n+1) => cost13 3 n i.val+penalty n i.val)

/-- Auxiliary interpolation. The physical Hamiltonian remains symH. -/
def well (n : ℕ) (s : ℝ) := (1-s) • spinH0 n+s • rightCost n

/-- The auxiliary diagonal cost is Hermitian. -/
theorem rightCost_self (n : ℕ) : (rightCost n).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- The right-well interpolation is Hermitian at all parameters. -/
theorem well_self (n : ℕ) (s : ℝ) : (well n s).IsHermitian :=
  ((spinH0_isHermitian n).smul (by simp [IsSelfAdjoint])).add
    ((rightCost_self n).smul (by simp [IsSelfAdjoint]))

/-- Constant part of the coherent expansion in the original units. -/
def anchor (n : ℕ) (s p D : ℝ) :=
  pairs n*n*((1-s)/4-D*p+s*(gSym 3 p/8+fall p*p))

/-- The extra diagonal is the entire difference between the real
and auxiliary paths. -/
theorem well_eq (n : ℕ) (s : ℝ) :
    well n s = symH 3 n s + s • diagonal (fun i : Fin (n+1) => penalty n i.val) := by
  ext i j
  by_cases h : i=j <;> simp [well,rightCost,symH,symHP,h]
  ring

private theorem drive (hn : 0 < n) (v : Fin (n+1) → ℝ) :
    mean v (spinH0 n) = pairs n/2*((n:ℝ)/2*(∑ i, v i^2) - mean v (spinSx n)) := by
  have he : mean v 1 = ∑ i, v i^2 := by simp [mean,sq]
  rw [spinH0,unitDriver,sub_eq_add_neg,← neg_one_smul ℝ (spinSx n),mean_smul,mean_add,
    mean_smul,mean_smul,he,Nat.cast_choose_two ℝ,Nat.cast_sub hn,Nat.cast_one,pairs]
  ring

/-- Exact quadratic form, including the two lower-order factors
from the number of distinct spectator pairs. -/
theorem Matched.energy (h : Matched s p D) (hn : 0 < n) (v : Fin (n+1) → ℝ) :
    mean v (well n s) = anchor n s p D*(∑ i, v i^2) + pairs n*D*kinetic p v +
      ∑ i, s*(residual n p i.val + penalty n i.val)*(v i)^2 := by
  rw [well,mean_add,mean_smul,mean_smul,drive hn,rightCost,mean_diag,kinetic]
  have move (i : Fin (n+1)) :
      ((1-s)*(pairs n/2*((n:ℝ)/2*(v i)^2)) +
        s*((v i)^2*(cost13 3 n i.val+penalty n i.val))) =
        anchor n s p D*(v i)^2 +
        pairs n*D*((((n:ℝ)-i.val)*p+i.val*(1-p))*(v i)^2) +
        s*(residual n p i.val + penalty n i.val)*(v i)^2 := by
    rw [anchor,residual]
    linarith only [congrArg (fun z => pairs n*i.val*z*(v i)^2) h.2.2]
  have hh := Finset.sum_congr (Eq.refl (Finset.univ : Finset (Fin (n+1)))) (fun i _ => move i)
  simp only [sum_add_distrib,← mul_sum] at hh
  linarith only [hh,congrArg (fun z => pairs n*z*mean v (spinSx n)) h.2.1]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
