/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.MeshThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transferring every integer panel margin to the closed physical interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace NumericBush

variable {x y : ℕ} {a b c e : ℤ} {s : ℝ} {l r : Node}

/-- The exact integer midpoint gives the arithmetic mean of the times. -/
theorem midpoint (h : 2*((x+y)/2) = x+y) :
    moment ((x+y)/2) = (moment x+moment y)/2 := by
  have he : (2:ℝ)*(((x+y)/2:ℕ):ℝ) = x+y := by exact_mod_cast h
  unfold moment
  rw [← add_div,← he]
  ring

/-- A strict integer panel margin survives rescaling to physical energies. -/
theorem margin (h : cutoff+4*e < a+b+2*c) :
    threshold cutoff+4*threshold e < threshold a+threshold b+2*threshold c := by
  unfold threshold
  rw [← mul_div_assoc,← add_div,← add_div,← mul_div_assoc,← add_div]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num [base])

/-- Each panel certifies its entire closed real interval, including both endpoints. -/
theorem panel {p : Panel} (hl : l.check = true) (h : p.check l = true) :
    p.right.check = true ∧ ∀ s ∈ Set.Icc (moment l.x) (moment p.right.x),
      threshold cutoff < bushLamGapAt 300 1 s := by
  simp only [Panel.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hlt,hm⟩,hi⟩,ha⟩,hb⟩,hr⟩,he⟩ := h
  have ht : moment l.x < moment p.right.x :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num [base])
  refine ⟨hr,fun _ hs => segment_bound (lower hl) (lower hr) ?_
    (margin ha) (margin hb) ht hs⟩
  rw [← midpoint hm]
  exact fun _ hv => high hi he hv

/-- Adjacent certified panels give a strict lower bound on their
union. The strict left endpoint allows the recursion to stop at a node. -/
theorem interval {ps : List Panel} (hl : l.check = true) (h : chain r l ps = true)
    (hs : s ∈ Set.Ioc (moment l.x) (moment r.x)) :
    threshold cutoff < bushLamGapAt 300 1 s := by
  induction ps generalizing l with
  | nil =>
    have he : l = r := of_decide_eq_true h
    exact False.elim (hs.1.not_ge (he.symm ▸ hs.2))
  | cons p ps ih =>
    rw [chain,Bool.and_eq_true] at h
    obtain ⟨hr,hp⟩ := panel hl h.1
    rcases le_or_gt s (moment p.right.x) with hh|hh
    · exact hp s ⟨hs.1.le,hh⟩
    exact ih hr h.2 ⟨hh,hs.2⟩

/-- A nonempty chain also includes its initial endpoint. -/
theorem closed {p : Panel} {ps : List Panel} (hl : l.check = true)
    (h : chain r l (p::ps) = true) (hs : s ∈ Set.Icc (moment l.x) (moment r.x)) :
    threshold cutoff < bushLamGapAt 300 1 s := by
  rcases hs.1.eq_or_lt with he|he
  · subst s
    have hv := (Bool.and_eq_true _ _).mp h
    have hp := hv.1
    simp only [Panel.check,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hh : l.x < p.right.x := hp.1.1.1.1.1.1
    exact (panel hl hv.1).2 _ ⟨le_rfl,
      (div_lt_div_of_pos_right (by exact_mod_cast hh : (l.x:ℝ) < p.right.x)
        (show (0:ℝ) < base by norm_num [base])).le⟩
  exact interval hl h ⟨he,hs.2⟩

end NumericBush

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
