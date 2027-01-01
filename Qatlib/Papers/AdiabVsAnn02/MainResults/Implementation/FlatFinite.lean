/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatFlux
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatWindow
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatRescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite upper bound on the actual minimum

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- Gap bound at the exact amplitude crossing of the physical chain. -/
theorem crossing_bound (hn : 3 ≤ n) (ht : 0 ≤ t) (hr : 2*t ≤ n*r)
    (hr₀ : 0 ≤ r) (hb : r < 1) (l : Fin (n+1)) (hl : notch n = l.val)
    (i : Fin n) (hi : 0 < i.val) (hx : 2*i.val ≤ l.val)
    (he : ∀ v, Ground (chain n t) v → |v 0| = |v l|) :
    gap n t ≤ ((n:ℝ)+1)^2*(2*t*n*r^i.val) := by
  have h : 0 < n := by omega
  obtain ⟨v,hv,heq,hd⟩ := separated (hermitian n t) (by rw [Fintype.card_fin];omega)
  have ha := he v hv
  have hp := peak h hl ht hr hb hv heq ha.ge
  have hc := cut_bound hn ht i (l:=l) (by omega) hv hd
  have hu := decay h hl ht hr hr₀ hv heq i.val i.castSucc le_rfl
    (by rw [Fin.val_castSucc];omega)
  have hg := gap_pos h ht
  calc
    _ ≤ gap n t * (((n:ℝ)+1)^2*(v 0*v l)^2) :=
      le_mul_of_one_le_right hg.le (absorb hv hp ha)
    _ = ((n:ℝ)+1)^2*(gap n t*(v 0*v l)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hc.trans (mul_le_mul_of_nonneg_left hu (by positivity))) (sq_nonneg _)

/-- The explicit upper estimate on the selected sequence. -/
def bound (k : ℕ) :=
  ((width k:ℝ)+1)^2*(2*stop k*width k*ratio k^span k)

/-- The true, strictly positive, ordered gap at its minimum obeys the estimate. -/
theorem finite (hk : 6 ≤ k) :
    0 < minimum (width k) ∧ minimum (width k) ≤ bound k := by
  obtain ⟨hd,hm,hn⟩ := range k
  have hw : 3 ≤ width k := by omega
  obtain ⟨s,hs,l,hl,he⟩ := equal_peaks hk
  have hx : 2*span k = l.val := hl.symm
  let i : Fin (width k) := ⟨span k,by omega⟩
  have hr := field_bounds hk
  have hu := crossing_bound hw hs.1 (show 2*s ≤ (width k:ℝ)*ratio k by
    rw [← field_eq];linarith [hs.2]) hr.1.le hr.2.1 l ((notch_at k).trans hl.symm)
    i hd hx.le he
  refine ⟨minimum_pos hw,(minimum_le hw hs.1).trans (hu.trans ?_)⟩
  unfold bound
  have hp := hr.1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2
      (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)) (pow_nonneg hp.le _)) (sq_nonneg _)

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
