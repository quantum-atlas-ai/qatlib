/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A competitor on two adjacent weights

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



/-- Support on the two ends of a single physical edge. -/
def probe (i : Fin n) (c : ℝ) : Fin (n+1) → ℝ :=
  Pi.single i.castSucc 1 + Pi.single i.succ c

/-- Linear functional defined by the two weights. -/
theorem read_probe (i : Fin n) (c : ℝ) (v : Fin (n+1) → ℝ) :
    ∑ j, probe i c j*v j = v i.castSucc + c*v i.succ := by
  simp [probe,Pi.single_apply,add_mul,sum_add_distrib]

/-- Squared length before normalization. -/
theorem probe_norm (i : Fin n) (c : ℝ) : ∑ j, (probe i c j)^2 = 1+c^2 := by
  have hij : i.castSucc ≠ i.succ := by intro h;have := congrArg Fin.val h;simp at this
  simp only [sq,read_probe]
  simp [probe,hij,hij.symm]

/-- Energy includes the exact signed hopping term twice. -/
theorem probe_mean (i : Fin n) (t c : ℝ) :
    mean (probe i c) (chain n t) =
      cost n i.val + c^2*cost n (i.val+1) - 2*c*t*edge n i.val := by
  have h (j : Fin (n+1)) : (chain n t *ᵥ probe i c) j =
      chain n t j i.castSucc + c*chain n t j i.succ := by
    rw [mulVec,dotProduct_comm]
    exact read_probe i c (chain n t j)
  have h₁ : chain n t i.succ i.castSucc = chain n t i.castSucc i.succ := by
    simpa using (hermitian n t).apply i.castSucc i.succ
  rw [mean,read_probe,h,h,h₁,diagonal_entry,diagonal_entry,hopping_entry,
    Fin.val_castSucc,Fin.val_succ]
  ring

/-- At an incident coupling of at least 4n a neighbour costing at most
3n² brings the energy below −1. -/
theorem below (i : Fin n) (h₀ : cost n i.val ≤ 3*(n:ℝ)^2)
    (h₁ : cost n (i.val+1) = 1) (hw : 4*n ≤ t*edge n i.val)
    (hv : Ground (chain n t) v) : mean v (chain n t) < -1 := by
  have h := ground_lower (hermitian n t) hv (probe i n)
  rw [probe_norm,probe_mean,h₁] at h
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := i.isLt;omega)
  have ha := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 1+(n:ℝ)^2)
  nlinarith only [ha,h,h₀,one_le_pow₀ (n:=2) hn]

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
