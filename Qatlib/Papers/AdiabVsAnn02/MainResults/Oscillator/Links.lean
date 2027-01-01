/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Chains
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completing the square at every physical link and in every root block
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}

/-- Summing both endpoints of each link counts each incident diagonal once. -/
theorem links (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), (prevEdge n i+edge n i)*f i) =
      ∑ i ∈ range n, edge n i*(f (i+1)+f i) := by
  simp only [add_mul,mul_add,sum_add_distrib]
  rw [sum_range_succ',sum_range_succ (fun i => edge n i*f i)]
  simp only [prev_next]
  simp [prevEdge,edge]

/-- Write the full spin-spin coupling as kinetic energy minus diagonal terms. -/
theorem gradient (n : ℕ) (s : ℝ) (F : ℕ → ℝ × ℝ) :
    (∑ i ∈ range n, drive s*edge n i*mass₂ (F (i+1)-F i)) =
      (∑ i ∈ range (n+1), drive s*(prevEdge n i+edge n i)*mass₂ (F i))-
      (1-s)*∑ i ∈ range n, edge n i*pair₂ (F i) (F (i+1)) := by
  have hl := congrArg (drive s * ·) (links n (fun i => mass₂ (F i)))
  simp only [mul_sum,← mul_assoc] at hl
  rw [hl,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mass₂,pair₂,drive,Prod.fst_sub,Prod.snd_sub]
  ring

/-- Root deviation orthogonal to the ground direction, before normalization. -/
def deviation (r : ℝ) (v : ℝ × ℝ) := v.1-r*v.2

/-- The exact root quadratic form exposes its nonnegative excitation penalty. -/
theorem local_form (hs : s < 1) (i : Fin (n+1)) (x y : ℝ) :
    drive s*n*mass₂ (x,y)+StrongField.localCost 1 s i x y =
      block n i s*mass₂ (x,y)+
        rootHop n s/axisRatio n s i*(x-axisRatio n s i*y)^2 := by
  have ht := block_action n i hs 0
  have hu := block_action n i hs 1
  simp only [toll,axis,ite_true,ite_eq_right (by decide : (1:Fin 2) ≠ 0),mul_one,
    show (0:Fin 2).rev = 1 from rfl,show (1:Fin 2).rev = 0 from rfl] at ht hu
  have ha := ratio_pos hs (argument n i)
  have hv : rootHop n s/axisRatio n s i = localBase n s+s*((n:ℝ)-i.val)-block n i s := by
    rw [axisRatio,div_eq_iff ha.ne']
    exact ht.symm
  rw [hv,axisRatio]
  have hc : StrongField.coupling n 1 s = rootHop n s := by
    simp [StrongField.coupling,strength,rootHop,N]
  have hd : localBase n s = drive s*n+rootHop n s := by
    rw [localBase,rootHop];ring
  rw [StrongField.localCost,hc,mass₂]
  simp only
  linear_combination -(x^2+y^2) * hd + (2*x*y-ratio s (argument n i)*y^2) * ht + y^2 * hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
