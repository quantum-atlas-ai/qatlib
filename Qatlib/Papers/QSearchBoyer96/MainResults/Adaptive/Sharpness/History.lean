/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness.Sizes
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Positive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A positive-probability history with exact rounding despite excess error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


/-- The observed labels really are the lower neighbours on the two
adaptively chosen grids. -/
theorem history :
    ∃ p : Pair 1331133 14,
      p.1.val = 36 ∧ p.2.val = 295 ∧
      p.1.val < (first 1331133 14:ℝ) * phase 1331133 67 ∧
      (first 1331133 14:ℝ) * phase 1331133 67 < p.1.val + 1 ∧
      p.2.val < (nextSize 1331133 14 p.1:ℝ) * phase 1331133 67 ∧
      (nextSize 1331133 14 p.1:ℝ) * phase 1331133 67 < p.2.val + 1 := by
  let z : Fin (first 1331133 14) := ⟨36,by rw [first_eq];decide⟩
  have hz : z.val = 36 := rfl
  have hq := second_eq z hz
  let w : Fin (nextSize 1331133 14 z) := ⟨295,by rw [hq];decide⟩
  refine ⟨⟨z,w⟩,rfl,rfl,?_⟩
  change ((36:ℕ):ℝ) < _ ∧ _ < ((36:ℕ):ℝ) + 1 ∧
    ((295:ℕ):ℝ) < (nextSize 1331133 14 z:ℝ) * phase 1331133 67 ∧
    (nextSize 1331133 14 z:ℝ) * phase 1331133 67 < ((295:ℕ):ℝ) + 1
  rw [first_eq,hq]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [bins.1],by linarith only [bins.2],
    by linarith only [bins.1],by linarith only [bins.2]⟩

/-- A counterexample to transplanting the simplified radius to the
adaptive choice. The source explicitly makes a simplifying substitution.
The actual rounding guarantee remains valid on this very same history. -/
theorem excess (S : Finset (Fin 1331133)) (hS : S.card = 67) :
    ∃ p : Pair 1331133 14,
      p.1.val = 36 ∧ p.2.val = 295 ∧
      0 < (pairLaw (by decide) S 14).prob p ∧
      p ∈ pairClose 1331133 67 14 ∧
      2*pi/14 + pi^2/(14^2*67) < |estimate 1331133 p.2 - 67| ∧
      |estimate 1331133 p.2 - 67| < 1/2 ∧ rounded 1331133 p.2 = 67 := by
  obtain ⟨p,hz,hw,hl,hu,hl',hu'⟩ := history
  have hs := sizes 1331133 14 p.1
  have ha := neighbour (by omega : 0 < first 1331133 14) (z := p.1) hl hu
  have hb := neighbour (by omega : 0 < nextSize 1331133 14 p.1) (z := p.2) hl' hu'
  refine ⟨p,hz,hw,?_,Finset.mem_sigma.mpr ⟨ha,hb⟩,?_,?_,?_⟩
  · have hj : 0 < S.card := by omega
    have hk : S.card < 1331133 := by omega
    exact mul_pos (positive (by decide) S hs.1 hj hk p.1 (hS.symm ▸ hl) (hS.symm ▸ hu))
      (positive (by decide) S hs.2 hj hk p.2 (hS.symm ▸ hl') (hS.symm ▸ hu'))
  · have he := underestimate (second_eq p.1 hz) p.2 hw
    exact lt_of_lt_of_le (by linarith only [he,simplified]) (neg_le_abs _)
  · simpa only [Nat.cast_ofNat] using half (by decide) (by decide) le_rfl ha hb
  · simpa only [Nat.cast_ofNat] using round_eq (by decide) (by decide) le_rfl ha hb

/-- Nonvacuity with an actual marked subset. In particular a purported
uniform transfer of the simplified bound cannot be repaired by dropping
zero-probability histories. -/
theorem attained :
    ∃ (S : Finset (Fin 1331133)) (p : Pair 1331133 14),
      S.card = 67 ∧ 0 < (pairLaw (by decide) S 14).prob p ∧
      p ∈ pairClose 1331133 67 14 ∧
      2*pi/14 + pi^2/(14^2*67) < |estimate 1331133 p.2 - 67| ∧
      |estimate 1331133 p.2 - 67| < 1/2 ∧ rounded 1331133 p.2 = 67 := by
  let S := Finset.univ.map (Fin.castLEEmb (by decide : 67 ≤ 1331133))
  have hS : S.card = 67 := by unfold S;rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  obtain ⟨p,_,_,h⟩ := excess S hS
  exact ⟨S,p,hS,h⟩

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness
