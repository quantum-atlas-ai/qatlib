/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitSegment
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From adjacent rational panels to a continuous physical gap enclosure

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

variable {B : ℕ} {L U : ℤ} {v w : Node} {p : Panel} {ps : List Panel}

private theorem margin {e f g h : ℤ} (hb : 0 < B) (he : L+4*h < e+f+2*g) :
    level B L+4*level B h < level B e+level B f+2*level B g := by
  unfold level
  rw [← mul_div_assoc,← add_div,← add_div,← mul_div_assoc,← add_div]
  exact div_lt_div_of_pos_right (by exact_mod_cast he) (by positivity)

private theorem midpoint {x y : ℕ} (B : ℕ) (h : 2*((x+y)/2) = x+y) :
    time B ((x+y)/2) = (time B x+time B y)/2 := by
  have he : (2:ℝ)*(((x+y)/2:ℕ):ℝ) = x+y := by exact_mod_cast h
  unfold time
  rw [← add_div,← he]
  ring

/-- Every accepted panel bounds the gap at every real time inside it. -/
theorem panel (hn : 0 < n) (hb : 0 < B) (hv : v.valid q n B = true)
    (hp : p.valid q n B L v = true) :
    p.last.valid q n B = true ∧ ∀ s ∈ Set.Icc (time B v.x) (time B p.last.x),
      level B L < symGapAt q n s := by
  simp only [Panel.valid,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨hlt,hm⟩,hi⟩,ha⟩,hc⟩,hr⟩,he⟩ := hp
  have ht : time B v.x < time B p.last.x :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) (by positivity)
  refine ⟨hr,fun _ hs => whole_segment hn (endpoint hn hb hv) (endpoint hn hb hr) ?_
    (margin hb ha) (margin hb hc) ht hs⟩
  rw [← midpoint B hm]
  exact fun _ h => ground_upper_bound hb hi he h

/-- Induction over a contiguous list with a fixed terminal node. -/
theorem covered (hn : 0 < n) (hb : 0 < B) (hv : v.valid q n B = true)
    (hh : stretch q n B L w v ps = true) (ho : v.x < w.x)
    (hs : s ∈ Set.Icc (time B v.x) (time B w.x)) : level B L < symGapAt q n s := by
  induction ps generalizing v with
  | nil =>
    have he : v = w := of_decide_eq_true hh
    exact (ho.ne (congrArg Node.x he)).elim
  | cons p ps ih =>
    rw [stretch,Bool.and_eq_true] at hh
    obtain ⟨hr,hp⟩ := panel hn hb hv hh.1
    rcases le_or_gt s (time B p.last.x) with he|he
    · exact hp s ⟨hs.1,he⟩
    have hx := he.trans_le hs.2
    have ht : p.last.x < w.x := by
      unfold time at hx
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < B)).mp hx
    exact ih hr hh.2 ht ⟨he.le,hs.2⟩

/-- A separate rational-time test suffices for the strict upper bound. -/
theorem trial {p : Trial} (hn : 0 < n) (hb : 0 < B) (hp : p.valid q n B U = true) :
    symGap q n < level B U := by
  simp only [Trial.valid,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨ht,hi⟩,hj⟩,he⟩,hu⟩,hl⟩,hh⟩ := hp
  have hs : time B p.x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold time; positivity,div_le_one_of_le₀ (by exact_mod_cast ht) (Nat.cast_nonneg _)⟩
  obtain ⟨z,hz,_⟩ := separated (symH_isHermitian q n (time B p.x))
    (by rw [Fintype.card_fin]; omega)
  have ha := ground_lower_bound hb hl hz
  have hc := next_upper_bound hb hn hi hj he hh hz
  have hd : level B p.hi-level B p.lo < level B U := by
    rw [level,level,level,← sub_div]
    exact div_lt_div_of_pos_right (by exact_mod_cast hu) (by positivity)
  exact (ActionRate.minimum_le q n hs).trans_lt (by linarith only [ha,hc,hd])

/-- Physical conclusion of a whole mesh certificate. -/
def Certified (q n B : ℕ) (L U : ℤ) := symGap q n ∈ Set.Ioo (level B L) (level B U)

/-- The tests imply a bracket of the attained continuous minimum. -/
theorem from_tests {p : Trial} (hn : 0 < n) (hb : 0 < B) (hv : v.x = 0) (hw : w.x = B)
    (hl : v.valid q n B = true) (he : stretch q n B L w v ps = true)
    (hu : p.valid q n B U = true) : Certified q n B L U := by
  obtain ⟨s,hs,hm⟩ := symmetric_attains q n
  refine ⟨?_,trial hn hb hu⟩
  rw [← hm]
  apply covered hn hb hl he (by omega)
  simpa only [time,hv,hw,Nat.cast_zero,zero_div,div_self (by positivity : (B:ℝ) ≠ 0)] using hs

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
