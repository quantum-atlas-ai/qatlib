/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Minor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite inverse-power comparison for the ordered bush gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}
variable {m : ℕ} {M : ℝ}

/-- Summing the path bounds on all two-site minors gives a physical
ordered-gap inequality. The loss includes all choices of the root bit. -/
theorem Rival.poincare (h : Rival n s X Y) (hc : Crossing n X m) :
    1 ≤ N n^(m+11)*bushLamGapAt n 1 s := by
  have he := (ActionRate.minors h.band.ground.1 h.unit).symm.trans_le
    (sum_le_sum (s := univ) (fun z _ => sum_le_sum (s := univ) (fun w _ => h.minor_all hc z w)))
  simp only [h.orthogonal,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he
  have hn := size_pos n
  have hg := h.nonneg
  have hh : 36 ≤ N n^6 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.band.path.two 6]
  have hl := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ N n^m*N n^5*bushLamGapAt n 1 s by positivity)
  rw [show (n:ℝ)+1 = N n from rfl,pow_add] at he
  rw [pow_add]
  linarith only [he,hl]

/-- A single constant bounding all peak comparisons suffices at each
physical size, with an explicit degree for the resulting polynomial. -/
theorem Regular.lower (h : Regular n s) (hm : 0 < m) (hd : M ≤ m)
    (hM : M+M*m < chooseTwo m) (hpeak : ∀ X, Band n s X → PeakControl n s X M) :
    1 ≤ N n^((5+3*m)*2+3+11)*bushLamGapAt n 1 s := by
  obtain ⟨X,Y,hh⟩ := h.rival
  exact hh.poincare (hh.band.crossing hm hd hM (hpeak X hh.band))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
