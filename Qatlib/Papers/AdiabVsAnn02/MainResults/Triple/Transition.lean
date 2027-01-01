/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Coexist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unique switch in the global minimizers of the scalar potential
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

variable {t : ℝ}

/-- Optimal kinetic energy is nondecreasing as the path parameter increases. -/
theorem ordered (hs : 0 ≤ s) (hst : s < t) (hu : Best q s u) (hv : Best q t v) :
    K u ≤ K v := by
  have h₁ := mul_le_mul_of_nonneg_left (hu.2 v hv.1) (hs.trans hst.le)
  have h₂ := mul_le_mul_of_nonneg_left (hv.2 u hu.1) hs
  unfold V at h₁ h₂
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
  linarith only [h₁,h₂]

/-- Once a left minimizer exists, no right minimizer can occur later. -/
theorem no_return (hq : 3 ≤ q) (hs : 0 ≤ s) (hst : s < t)
    (hu : Best q s u) (hv : Best q t v) (hl : u < 1/2) (hr : 37/80 ≤ v) : False :=
  (above hq hs hu hl).not_ge ((ordered hs hst hu hv).trans (below hq (hs.trans hst.le) hv hr).le)

/-- Before the critical time every minimizing weight is to the
right of one half, except at the very beginning. -/
theorem earlier (hq : 3 ≤ q) (hc : Crossing q s) (ht : 0 < t) (hts : t < s)
    (hb : Best q t u) : 1/2 < u := by
  obtain ⟨_,_,v,_,hv,_,hr⟩ := hc
  rcases lt_trichotomy u (1/2) with h|rfl|h
  · exact (no_return hq ht.le hts hb hv h (by linarith only [hr])).elim
  · exact (no_middle hq ht hb).elim
  exact h

/-- After the critical time every minimizing weight is strictly to
the left of the cut, hence strictly left of one half. -/
theorem later (hq : 3 ≤ q) (hc : Crossing q s) (hst : s < t)
    (hb : Best q t u) : u < 37/80 := by
  obtain ⟨hs,v,_,hv,_,hl,_⟩ := hc
  exact lt_of_not_ge (no_return hq hs.1.le hst hv hb hl)

/-- The scalar coexistence point of Eq. (23) is unique for every
integer penalty q ≥ 3. -/
theorem transition (hq : 3 ≤ q) : ∃! s, Crossing q s := by
  obtain ⟨s,hs⟩ := crossing_exists hq
  refine ⟨s,hs,fun t ht => ?_⟩
  obtain ⟨ht',u,v,hu,hv,hl,hr⟩ := ht
  rcases lt_trichotomy t s with h|h|h
  · linarith only [hl,earlier hq hs ht'.1 h hu]
  · exact h
  · linarith only [hr,later hq hs h hv]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
