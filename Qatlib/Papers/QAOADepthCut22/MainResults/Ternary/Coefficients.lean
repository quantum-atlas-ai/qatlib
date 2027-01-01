/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Table

@[expose] public section

/-!
# Correctness of local interval coefficients

The hypotheses refer to the printed angle intervals, the preceding
row, and a bound on each exponential argument. The two mismatch
orientations must reverse together.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Table

/-- Independent enclosures for the two coordinates of a complex number. -/
def Encloses (x : Ball × Ball) (z : ℂ) := x.1.Holds z.re ∧ x.2.Holds z.im

/-- The numerical angles include the real ones on the indicated prefix. -/
def Angles (T : Table) (P : Input) (m : ℕ) : Prop :=
  ∀ i < m, (T.beta i).Holds (P.beta i) ∧ (T.gamma i).Holds (P.gamma i)

variable {T : Table} {P : Input} {t : ℕ}

theorem Valid.rotation (h : T.Valid t) (hb : (T.beta t).Holds (P.beta t)) :
    (T.drive.c t).Holds (P.drive.c t) ∧ (T.drive.s t).Holds (P.drive.s t) := by
  have he := (hb.times 2).circular h.1
  rw [Nat.cast_ofNat] at he
  exact he

theorem Valid.initial (h : T.Valid t) (hg : (T.gamma t).Holds (P.gamma t)) :
    (T.initial t).Covers (P.initial t) := by
  have he := ((hg.mul hg).times 2).neg.exponential h.2.1
  rw [Nat.cast_ofNat,← sq] at he
  exact ⟨Ball.holds_one,Ball.holds_zero,he,he⟩

private theorem positive (h : T.Valid t) (hu : T.Angles P (t+1))
    {i : ℕ} (hi : i < t) (he : Encloses (T.value t i) (P.matrix i t)) :
    (T.factor i t).Covers (P.influence i t false) := by
  have hb := h.2.2 ⟨i,hi⟩
  have hk := (((hu t (Nat.lt_succ_self _)).2.mul
      (hu i (Nat.lt_succ_of_lt hi)).2).times 4).neg
  have hi' : (T.phase i t).1.Holds ((-4 * P.gamma i * P.gamma t) * (P.matrix i t).re) := by
    convert hk.mul he.1 using 1
    · rfl
    push_cast
    ring
  have hj' : (T.phase i t).2.Holds ((-4 * P.gamma i * P.gamma t) * (P.matrix i t).im) := by
    convert hk.mul he.2 using 1
    · rfl
    push_cast
    ring
  have hm : (-(T.phase i t).1).small := by
    change (T.phase i t).1.n+(T.phase i t).1.p+(T.phase i t).1.r ≤ 4*Ball.unit
    rw [Nat.add_comm _ (T.phase i t).1.p]
    exact hb.1
  have hh := hj'.circular hb.2
  exact ⟨hh.1,hh.2,hi'.exponential hb.1,hi'.neg.exponential hm⟩

private theorem switched (P : Input) (i t : ℕ) :
    P.influence i t true = (P.influence i t false).reverse := by
  simp [Input.influence,Field.coupling,Field.reverse,Real.cos_neg,Real.sin_neg]

theorem Valid.link (h : T.Valid t) (hu : T.Angles P (t+1))
    {i : ℕ} (hi : i < t) (he : Encloses (T.value t i) (P.matrix i t)) (d : Bool) :
    (T.drive.link i t d).Covers (P.drive.link i t d) := by
  have hp := positive h hu hi he
  cases d
  · exact hp
  · change (T.factor i t).reverse.Covers (P.influence i t true)
    rw [switched]
    exact hp.reverse

end Table

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
