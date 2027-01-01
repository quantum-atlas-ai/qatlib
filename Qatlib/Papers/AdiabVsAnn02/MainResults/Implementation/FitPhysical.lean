/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitPivots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-penalty interpretation of the integer sweep in physical units

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

open Inertia
namespace Test

variable (T : Test q n)

private theorem strength_eq (h : T.check = true) :
    (T.strength:ℝ) = 6*((T.b:ℝ)-T.a)*(Nat.choose (n-1) 2:ℝ) := by
  have hp : T.a ≤ T.b := of_decide_eq_true ((Bool.and_eq_true _ _ |>.mp h).1)
  rw [strength,← Nat.choose_two_right,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_ofNat]

/-- The physical coefficient is independent of the penalty q. -/
theorem bond_sq (h : T.check = true) (i : Fin n) :
    T.units.bond i^2 = (T.link (i.val+1):ℝ) := by
  have he := T.strength_eq h
  rw [TripleNumeric.Cert.bond,link,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub (by omega : i.val+1 ≤ n+1),he]
  simp only [units,Nat.cast_add,Nat.cast_one,edge,mul_pow]
  rw [Real.sq_sqrt (mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast i.isLt.le)))]
  ring

private theorem diagonal_entry (hb : 0 < T.b) (h : T.check = true) (i : Fin (n+1)) :
    (T.diag i : ℝ) = T.units.scale*((1-T.units.time)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2)+
      T.units.time*cost13 q n i-T.units.level) := by
  have hp : (T.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold diag units TripleNumeric.Cert.time TripleNumeric.Cert.level TripleNumeric.Cert.scale cost13
  dsimp only
  push_cast
  rw [T.strength_eq h]
  field_simp
  ring

/-- The integer diagonal changes with q, but the kinetic term agrees
exactly with that of the three-penalty calculation. -/
theorem energy (q : ℕ) (v : Fin (n+1) → ℝ) (s E : ℝ) :
    Inertia.excess (symH q n s) E v =
      (∑ i, ((1-s)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2)+s*cost13 q n i.val-E)*v i^2)-
        (1-s)*(Nat.choose (n-1) 2:ℝ)*∑ i : Fin n, edge n i*v i.castSucc*v i.succ := by
  rw [Inertia.excess,symH,spinH0,mean_add,mean_smul,mean_smul,mean_smul,driver,transverse,
    symHP,mean_diag]
  have hs (i : Fin (n+1)) : s*cost13 q n i*v i^2 = s*(v i^2*cost13 q n i) := by ring
  simp only [Inertia.mass,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,hs,← mul_sum]
  ring

/-- Equality of quadratic forms after scaling by the positive multiplier. -/
theorem scaled (hb : 0 < T.b) (h : T.check = true) (v : Fin (n+1) → ℝ) :
    tri (fun i => (T.diag i:ℝ)) T.units.bond v =
      T.units.scale*Inertia.excess (symH q n T.units.time) T.units.level v := by
  rw [tri,energy,mul_sub,mul_sum,← mul_assoc,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [diagonal_entry T hb h]; ring
  apply sum_congr rfl
  intro i _
  have he : 2*T.units.bond i =
      T.units.scale*((1-T.units.time)*(Nat.choose (n-1) 2:ℝ))*edge n i := by
    have hp : (T.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
    unfold TripleNumeric.Cert.bond TripleNumeric.Cert.scale TripleNumeric.Cert.time units
    dsimp only
    field_simp
    ring
  rw [he]
  ring

end Test

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
