/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact nearest-neighbor rows on the forbidden strip
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- The two Hamiltonians agree in every row throughout the forbidden strip. -/
theorem strip_penalty (hn : 10000 ≤ n) {w : ℕ} (hw : Interior n w 0) :
    penalty n w = 0 := by
  unfold Interior at hw
  exact ite_eq_right (by omega : ¬7*w ≤ 3*n)

/-- Exact coefficient in a row, with separate entries for its two neighbors. -/
theorem physical_entry (n : ℕ) (s : ℝ) (i j : Fin (n+1)) :
    symH 3 n s i j = (if i=j then onsite 3 n i.val s else 0) -
      (if i.val+1=j.val then hopping n i.val s else 0) -
      (if j.val+1=i.val then hopping n j.val s else 0) := by
  simp only [symH,symHP,spinH0,unitDriver,spin_split,upper,Matrix.add_apply,Matrix.smul_apply,
    transpose_apply,Matrix.sub_apply,smul_eq_mul,one_apply,diagonal_apply,Matrix.of_apply]
  by_cases h : i=j
  · subst j
    simp [onsite]
    ring
  simp only [ite_eq_right h,hopping]
  split <;> split <;> ring

/-- Individual complex components of a lifted real matrix action. -/
theorem component (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v : Sector n) (i : Fin (n+1)) :
    lift A v i = ∑ j, (A i j:ℂ)*v j := by
  change (Complex.ofRealHom.mapMatrix A *ᵥ v.ofLp) i = _
  simp [mulVec,dotProduct]

/-- The diagonal of the right problem acts by pointwise multiplication. -/
theorem diagonal_apply (f : Fin (n+1) → ℝ) (v : Sector n) (i : Fin (n+1)) :
    lift (diagonal f) v i = (f i:ℂ)*v i := by
  simp [component,Matrix.diagonal_apply,apply_ite Complex.ofReal]

/-- The exact complex row equation on the forbidden strip. -/
theorem strip_row (hn : 10000 ≤ n) {i : Fin (n+1)} (hi : Interior n i.val 0)
    (s : ℝ) (v : Sector n) :
    aux n s v i = (onsite 3 n i.val s:ℂ)*v i -
      (hopping n i.val s:ℂ)*v ⟨i.val+1,by unfold Interior at hi;omega⟩ -
      (hopping n (i.val-1) s:ℂ)*v ⟨i.val-1,by omega⟩ := by
  let j : Fin (n+1) := ⟨i.val+1,by unfold Interior at hi;omega⟩
  let k : Fin (n+1) := ⟨i.val-1,by omega⟩
  have hf (a : Fin (n+1)) : i.val+1=a.val ↔ a=j := by
    rw [Fin.ext_iff]
    exact eq_comm
  have hb (a : Fin (n+1)) : a.val+1=i.val ↔ a=k := by
    rw [Fin.ext_iff]
    unfold Interior at hi
    dsimp [k]
    omega
  rw [aux,well_eq,lift_add,lift_scale,_root_.add_apply,
    _root_.smul_apply]
  simp only [PiLp.add_apply,PiLp.smul_apply,diagonal_apply,strip_penalty hn hi,
    Complex.ofReal_zero,zero_mul,smul_zero,add_zero]
  rw [component]
  simp only [physical_entry,hf,hb,Complex.ofReal_sub,apply_ite Complex.ofReal,
    Complex.ofReal_zero,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq,sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  rfl

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
