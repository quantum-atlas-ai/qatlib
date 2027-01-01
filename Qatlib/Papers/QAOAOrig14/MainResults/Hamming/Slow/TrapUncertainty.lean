/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricPotential
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeSecond
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform uncertainty estimate in the spin sector
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent
open Finset Real Set Matrix
variable {n : ℕ} {p : ℝ}

/-- Quadratic form of the one-particle comparison, normalized to
have its first excitation at energy one. -/
def kinetic (p : ℝ) (v : Fin (n+1) → ℝ) :=
  (∑ i, (((n:ℝ)-i.val)*p+i.val*(1-p))*(v i)^2) -
    2*√(p*(1-p))*mean v (spinSx n)

/-- Exact edge expansion of the real spin expectation. -/
theorem spin_edges (v : Fin (n+1) → ℝ) :
    mean v (spinSx n) =
      ∑ i : Fin n, edge n i.val * v i.castSucc * v i.succ := by
  rw [spin_split,mean_add,mean_transpose,← two_mul,mean,Fin.sum_univ_castSucc]
  have he : (upper n *ᵥ v) (Fin.last n) = 0 := by simp [upper_apply]
  rw [he,mul_zero,add_zero,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [upper_apply,dite_eq_left (show i.castSucc.val < n from i.isLt)]
  change 2*(v i.castSucc*(1/2*edge n i.val*v i.succ)) = _
  ring

private theorem edges_bound (v : Fin (n+1) → ℝ) (r : ℝ) :
    2*r*mean v (spinSx n) ≤
      ∑ i, (r^2+i.val*((n:ℝ)-i.val)+n/2)*(v i)^2 := by
  let A (i : Fin (n+1)) := (r^2+((i.val:ℝ)+1)*((n:ℝ)-i.val))*(v i)^2/2
  let B (i : Fin (n+1)) := (r^2+i.val*((n:ℝ)-i.val+1))*(v i)^2/2
  have ha : 0 ≤ A (Fin.last n) := by
    simp only [A,Fin.val_last,sub_self,mul_zero,add_zero]
    positivity
  have hb : 0 ≤ B 0 := by
    simp only [B,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero]
    positivity
  have h (i : Fin n) :
      2*r*(edge n i.val*v i.castSucc*v i.succ) ≤ A i.castSucc + B i.succ := by
    have hp : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    have he : edge n i.val^2 = ((i.val:ℝ)+1)*((n:ℝ)-i.val) :=
      sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr hp.le))
    simp only [A,B,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rw [show (n:ℝ)-(i.val+1)+1 = n-i.val by ring,← he]
    linarith only [sq_nonneg (r*v i.castSucc-edge n i.val*v i.succ),
      sq_nonneg (r*v i.succ-edge n i.val*v i.castSucc)]
  rw [spin_edges,mul_sum]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_add_distrib]
  calc
    _ ≤ (∑ i, A i) + ∑ i, B i := by
      rw [Fin.sum_univ_castSucc A,Fin.sum_univ_succ B]
      exact add_le_add (le_add_of_nonneg_right ha) (le_add_of_nonneg_left hb)
    _ = _ := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold A B; ring

/-- The kinetic form bounds the second moment of the displacement
from the matched mean. The additive term is n/2 times the squared norm. -/
theorem uncertainty (hp : p ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ) :
    (∑ i, ((i.val:ℝ)-n*p)^2*(v i)^2) ≤
      n*kinetic p v + (n:ℝ)/2*(∑ i, (v i)^2) := by
  have he := edges_bound v ((n:ℝ)*√(p*(1-p)))
  rw [mul_pow _ _ 2,sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))] at he
  rw [kinetic,mul_sub,sub_add_eq_add_sub,le_sub_iff_add_le,
    show (n:ℝ)*(2*√(p*(1-p))*mean v (spinSx n)) =
      2*(n*√(p*(1-p)))*mean v (spinSx n) by ring]
  refine (add_le_add le_rfl he).trans_eq ?_
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
