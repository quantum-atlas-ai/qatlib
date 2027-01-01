/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushState
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushPositive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual two-chain Hamiltonian of Eq. (49)

In the stored basis, root index zero means that the root bit is on.
The diagonal entries include the common driver shift and the exact unit
penalty of the off branch. Both chains use the same transverse spin.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- Distinguished bit and the layer index of the n ordinary bits. -/
abbrev Site (n : ℕ) := Fin 2 × Fin (n+1)

/-- Strength of the root term in Eq. (49). -/
def strength (n : ℕ) (d : ℝ) := d * ((n:ℝ)+1)

/-- Half the interpolation factor of the transverse driver. -/
def drive (s : ℝ) := (1-s)/2

/-- Original finite problem cost at a vertex of the two chains. -/
def price (z : Site n) := bushCost n (decide (z.1 = 0)) z.2.val

/-- Amplitudes restricted to a fixed root index. -/
def branch (v : Site n → ℝ) (a : Fin 2) (i : Fin (n+1)) := v (a,i)

/-- Both ordered levels exist in the reduced sector. -/
theorem size (n : ℕ) : 2 ≤ Fintype.card (Site n) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

/-- The diagonal cost is always nonnegative. -/
theorem price_nonneg (z : Site n) : 0 ≤ price z := by
  unfold price bushCost
  split
  · exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ z.2.isLt)
  · exact zero_le_one

/-- Only the final layer of the on branch can have cost below one. -/
theorem price_one (z : Site n) (hz : z.2.val < n) : 1 ≤ price z := by
  have h : (z.2.val:ℝ)+1 ≤ n := by exact_mod_cast hz
  unfold price bushCost
  split
  · linarith
  · exact le_rfl

/-- The finite cost is bounded above by n for a nonempty leaf set. -/
theorem price_le (hn : 1 ≤ n) (z : Site n) : price z ≤ n := by
  unfold price bushCost
  split
  · exact sub_le_self _ (by positivity)
  · exact_mod_cast hn

/-- Component of the initial driver, including the coupling to the other root. -/
theorem driver_apply (d : ℝ) (v : Site n → ℝ) (a : Fin 2) (i : Fin (n+1)) :
    (bushH0Lam n d *ᵥ v) (a,i) =
      strength n d / 2 * (v (a,i) - v (a.rev,i)) + (unitDriver n *ᵥ branch v a) i := by
  unfold mulVec dotProduct
  rw [Fintype.sum_prod_type]
  fin_cases a <;>
    simp [Fin.sum_univ_two,bushH0Lam,bushBitA,bushB,unitDriver,strength,
      branch,add_mul,sum_add_distrib,mul_ite,ite_mul,Fin.rev] <;> ring

/-- The diagonal element less an arbitrary spectral parameter E. -/
def surplus (d s E : ℝ) (z : Site n) :=
  drive s * (strength n d + n) + s * price z - E

/-- Coupled weight-chain equation, valid also at the two endpoints. -/
theorem row {v : Site n → ℝ} (he : bushHLam n d s *ᵥ v = E • v)
    (a : Fin 2) (i : Fin (n+1)) :
    surplus d s E (a,i) * v (a,i) =
      drive s * (strength n d * v (a.rev,i) + 2 * (spinSx n *ᵥ branch v a) i) := by
  have h := congrFun he (a,i)
  simp only [bushHLam,bushHP,add_mulVec,smul_mulVec,mulVec_diagonal,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,driver_apply,unitDriver,sub_mulVec,one_mulVec,
    Pi.sub_apply,branch] at h
  simp only [surplus,drive,price]
  linarith only [h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
