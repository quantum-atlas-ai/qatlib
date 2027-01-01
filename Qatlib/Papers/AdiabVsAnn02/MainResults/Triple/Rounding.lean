/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.LeftCertificate
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.RightCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rounding interval for the unique scalar transition in Figure 2
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

private theorem before_three {u : ℝ} (h : Best 3 (8681/20000) u) : 1/2 < u := by
  by_contra! hu
  have he := h.2 (7/10) (by constructor <;> norm_num)
  exact (left_exclude ⟨h.1.1,hu⟩).not_ge (he.trans right_witness.le)

private theorem after_three {u : ℝ} (h : Best 3 (4341/10000) u) : u < 1/2 := by
  by_contra! hu
  have he := h.2 (297/5000) (by constructor <;> norm_num)
  exact (right_exclude ⟨hu,h.1.2⟩).not_ge (he.trans left_witness.le)

/-- At q=3 the actual scalar coexistence parameter lies strictly
between 0.43405 and 0.4341. Thus the four-place number on p. 6 is
a correct rounding, and is not itself the exact point. -/
theorem rounded (h : Crossing 3 s) : s ∈ Set.Ioo (8681/20000:ℝ) (4341/10000) := by
  obtain ⟨hs,u,v,hu,hv,hl,hr⟩ := h
  obtain ⟨a,ha,_⟩ := best_exists 3 (8681/20000)
  obtain ⟨b,hb,_⟩ := best_exists 3 (4341/10000)
  have h₁ := before_three ha
  have h₂ := after_three hb
  constructor
  · rcases lt_trichotomy s (8681/20000) with h|rfl|h
    · exact (no_return le_rfl hs.1.le h hu ha hl
        (by linarith only [h₁])).elim
    · exact (hl.not_ge (before_three hu).le).elim
    exact h
  · rcases lt_trichotomy s (4341/10000) with h|rfl|h
    · exact h
    · exact (hr.not_ge (after_three hv).le).elim
    exact (no_return le_rfl (by norm_num) h hb hv h₂ (by linarith only [hr])).elim

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
