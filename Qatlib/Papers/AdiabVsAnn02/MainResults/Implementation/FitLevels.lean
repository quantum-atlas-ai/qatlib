/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitFactor
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitPanels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordered two-level bounds obtained from exact pivot signs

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

open Inertia QuantumSpike

/-- Common rational time convention. -/
def time (B x : ℕ) : ℝ := (x:ℝ)/B

/-- Physical energy corresponding to an integer threshold. -/
def level (B : ℕ) (e : ℤ) := (e:ℝ)/(2*B)

variable {B l₀ : ℕ} {e : ℤ} {v : Fin (n+1) → ℝ}

/-- No negative pivot puts the ground level above the tested number. -/
theorem ground_lower_bound (hb : 0 < B) (h : (below q n B l₀ e).check = true)
    (hv : Ground (symH q n (time B l₀)) v) :
    level B e ≤ mean v (symH q n (time B l₀)) := by
  let T := below q n B l₀ e
  have hg (i : Fin (n+1)) : 0 < T.pivot i := by
    simpa only [T,below,Bool.false_eq_true,ite_false] using T.pivot_sign h i
  have he := (T.excess_sign hb h v).mpr (sum_nonneg fun i _ =>
    mul_nonneg (hg i).le (sq_nonneg _))
  change 0 ≤ mean v (symH q n (time B l₀))-level B e*∑ i, (v i)^2 at he
  rwa [hv.1,mul_one,sub_nonneg] at he

/-- One exhibited negative direction bounds the ground level from above. -/
theorem ground_upper_bound (hb : 0 < B) (hi : i ≤ n)
    (h : (single q n B l₀ e i).check = true)
    (hv : Ground (symH q n (time B l₀)) v) : mean v (symH q n (time B l₀)) < level B e := by
  let T := single q n B l₀ e i
  let r : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hp : T.pivot r < 0 := by simpa [T,r,single] using T.pivot_sign h r
  obtain ⟨w,hw⟩ := one_negative T.pivot T.ratio r hp
  exact first_lt hv ⟨w,T.witness hb h hw⟩

/-- The complement of that direction is nonnegative, giving the next lower bound. -/
theorem next_lower_bound (hb : 0 < B) (hn : 0 < n) (hi : i ≤ n)
    (h : (single q n B l₀ e i).check = true)
    (hv : Ground (symH q n (time B l₀)) v) :
    level B e ≤ mean v (symH q n (time B l₀))+symGapAt q n (time B l₀) := by
  let T := single q n B l₀ e i
  let r : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hp (k : Fin (n+1)) (hk : k ≠ r) : 0 ≤ T.pivot k := by
    apply le_of_lt
    have he : k.val ≠ i := fun e => hk (Fin.ext e)
    simpa [T,single,he] using T.pivot_sign h k
  obtain ⟨w,hw⟩ := complement T.pivot T.ratio r hp
  exact second_level (symH_isHermitian q n (time B l₀)) (by rw [Fintype.card_fin];omega)
    w (level B e) (fun z hz => sub_nonneg.mp ((T.excess_sign hb h z).mpr (hw z hz))) hv

/-- Two certified negative pivots put the second level strictly below the threshold. -/
theorem next_upper_bound (hb : 0 < B) (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) (he : i ≠ j)
    (h : (double q n B l₀ e i j).check = true)
    (hv : Ground (symH q n (time B l₀)) v) :
    mean v (symH q n (time B l₀))+symGapAt q n (time B l₀) < level B e := by
  let T := double q n B l₀ e i j
  let r : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let s : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hd : r ≠ s := fun h => he (congrArg Fin.val h)
  have hr : T.pivot r < 0 := by simpa [T,r,double] using T.pivot_sign h r
  have hs : T.pivot s < 0 := by simpa [T,s,double] using T.pivot_sign h s
  refine second_lt (symH_isHermitian q n (time B l₀)) (by rw [Fintype.card_fin];omega) hv ?_
  intro u
  obtain ⟨w,hw,hw'⟩ := two_negative T.pivot T.ratio hd hr hs u
  exact ⟨w,hw,T.witness hb h hw'⟩

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
