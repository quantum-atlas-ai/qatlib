/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two matrix entries across the physical cut
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Failure of exact intertwining after the right-side restriction. -/
def defect (n : ℕ) (s : ℝ) := actual n s*side n-side n*aux n s

/-- Last left layer of the fixed physical cut. -/
def lastLeft (h : 10000 ≤ n) : Fin (n+1) :=
  ⟨cut n,by have := (cut_inside h).2.2;omega⟩

/-- First right layer of the fixed physical cut. -/
def firstRight (h : 10000 ≤ n) : Fin (n+1) :=
  ⟨cut n+1,by have := (cut_inside h).2.2;omega⟩

private theorem entry (h : 10000 ≤ n) (s : ℝ) (i j : Fin (n+1)) :
    symH 3 n s i j * retain n j - retain n i * well n s i j =
      (if i=firstRight h then if j=lastLeft h then hopping n (cut n) s else 0 else 0) -
      (if i=lastLeft h then if j=firstRight h then hopping n (cut n) s else 0 else 0) := by
  have ha : (lastLeft h).val = cut n := rfl
  have hb : (firstRight h).val = cut n+1 := rfl
  have hi : retain n i * well n s i j = retain n i * symH 3 n s i j := by
    by_cases e : i=j
    · subst j
      by_cases hx : cut n < i.val
      · have hp : penalty n i.val = 0 := by
          unfold cut at hx
          exact ite_eq_right (by omega : ¬7*i.val ≤ 3*n)
        simp [well_eq,hp]
      · simp [retain,hx]
    · simp [well_eq,e]
  rw [hi,retain,retain]
  by_cases x : cut n < i.val <;> by_cases y : cut n < j.val
  · simp [x,y,show i ≠ lastLeft h by omega,show j ≠ lastLeft h by omega]
  · rw [physical_entry]
    have k : j.val+1=i.val ↔ i=firstRight h ∧ j=lastLeft h := by omega
    simp only [ite_eq_left x,ite_eq_right y,ite_eq_right (by omega : i ≠ j),
      ite_eq_right (by omega : ¬i.val+1=j.val),ite_eq_right (by omega : i ≠ lastLeft h),k]
    by_cases e : i=firstRight h
    · by_cases f : j=lastLeft h <;> simp [e,f,ha]
    · simp [e]
  · rw [physical_entry]
    have k : i.val+1=j.val ↔ i=lastLeft h ∧ j=firstRight h := by omega
    simp only [ite_eq_right x,ite_eq_left y,ite_eq_right (by omega : i ≠ j),
      ite_eq_right (by omega : ¬j.val+1=i.val),ite_eq_right (by omega : i ≠ firstRight h),k]
    by_cases e : i=lastLeft h
    · by_cases f : j=firstRight h <;> simp [e,f,ha]
    · simp [e]
  · simp [x,y,show i ≠ firstRight h by omega,show j ≠ firstRight h by omega]

/-- The physical mismatch has exactly the two oriented hopping
entries across the cut. This identity holds on arbitrary input. -/
theorem defect_apply (h : 10000 ≤ n) (s : ℝ) (v : Sector n) :
    defect n s v =
      EuclideanSpace.single (firstRight h) ((hopping n (cut n) s:ℂ)*v (lastLeft h)) -
      EuclideanSpace.single (lastLeft h) ((hopping n (cut n) s:ℂ)*v (firstRight h)) := by
  apply WithLp.ofLp_injective
  funext i
  change actual n s (side n v) i - side n (aux n s v) i = _
  rw [actual,aux,component,side,Trap.diagonal_apply,component]
  simp only [Trap.diagonal_apply,mul_sum,← sum_sub_distrib]
  have ht (j : Fin (n+1)) : (symH 3 n s i j:ℂ)*((retain n j:ℂ)*v j) -
      (retain n i:ℂ)*((well n s i j:ℂ)*v j) =
      ((symH 3 n s i j * retain n j - retain n i * well n s i j : ℝ):ℂ)*v j := by
    push_cast
    ring
  simp only [ht,entry h,Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_zero,
    sub_mul,ite_mul,zero_mul,sum_sub_distrib,PiLp.sub_apply,EuclideanSpace.single,
    PiLp.single_apply]
  split_ifs <;> simp_all

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
