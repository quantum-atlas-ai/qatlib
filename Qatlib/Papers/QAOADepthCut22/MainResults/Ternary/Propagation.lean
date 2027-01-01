/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Vectors

@[expose] public section

/-!
# Propagation of enclosures through the real ternary scan

The link table is read only at pairs of indices strictly below the
length of the scan, in strictly increasing order. This ensures the
numerical certificate can be checked in increasing column order.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Drive

variable {m : ℕ} {x y z : Frame Ball} {a b d : Frame ℝ}

private theorem gather_sound {w : Four Ball} {v : Four ℝ} {f : Field Ball} {g : Field ℝ}
    {c s l r : Ball} {C S L R : ℝ}
    (hw : w.Covers v) (hc : c.Holds C) (hs : s.Holds S) (hf : f.Covers g)
    (hl : l.Holds L) (hr : r.Holds R)
    (hx : x.Covers m a) (hy : y.Covers m b) (hz : z.Covers m d) :
    (gather m w c s f l r x y z).Covers (m+1) (gather m v C S g L R a b d) := by
  have hA := (hf.1.mul hx.1.1).sub (hf.2.1.mul hx.1.2.1)
  have hB := (hf.2.1.mul hx.1.1).add (hf.1.mul hx.1.2.1)
  have hL := hl.mul (hy.1.2.2.1.add hy.1.2.2.2)
  have hR := hr.mul (hz.1.2.2.1.sub hz.1.2.2.2)
  refine ⟨⟨hA,(hc.mul hB).sub (hs.mul (hL.sub hR)),hL.add hR,
    (hs.mul hB).add (hc.mul (hL.sub hR))⟩,?_⟩
  intro i hi
  by_cases h : i = m
  · simp only [gather,ite_eq_left h]
    exact ⟨(hw.2.1.mul hA).sub (hw.1.mul hB),
      (hw.2.2.1.mul (hL.sub hR)).add (hw.2.2.2.mul (hL.add hR))⟩
  · have lt : i < m := by omega
    simp only [gather,ite_eq_right h]
    exact ⟨((hx.2 i lt).1.add (hy.2 i lt).1).add (hz.2 i lt).1,
      ((hx.2 i lt).2.add (hy.2 i lt).2).add (hz.2 i lt).2⟩

/-- All coefficients the length-m scan is allowed to use. -/
def Covers (E : Drive Ball) (m : ℕ) (D : Drive ℝ) : Prop :=
  (∀ (x : Ball) (a : ℝ), x.Holds a → (E.half x).Holds (D.half a)) ∧
  (∀ i < m, (E.c i).Holds (D.c i) ∧ (E.s i).Holds (D.s i)) ∧
  (∀ i j, i < j → j < m → ∀ b, (E.link i j b).Covers (D.link i j b))

variable {E : Drive Ball} {D : Drive ℝ}

theorem Covers.restrict (h : E.Covers (m+1) D) : E.Covers m D :=
  ⟨h.1,fun i hi => h.2.1 i (Nat.lt_succ_of_lt hi),
    fun i j hij hj => h.2.2 i j hij (Nat.lt_succ_of_lt hj)⟩

/-- Soundness of the entire interval recursion, including its stored
functional for future marks. -/
theorem Covers.scan {u : ℕ → Field Ball} {f : ℕ → Field ℝ} {w : Four Ball} {v : Four ℝ}
    (he : E.Covers m D) (hu : ∀ i < m, (u i).Covers (f i)) (hw : w.Covers v) :
    (E.scan m u w).Covers m (D.scan m f v) := by
  induction m generalizing u f w v with
  | zero =>
    rw [Drive.scan,Drive.scan]
    exact ⟨⟨Ball.holds_one,Ball.holds_zero,Ball.holds_one,Ball.holds_zero⟩,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    have hc := he.2.1 m (Nat.lt_succ_self _)
    have hf := hu m (Nat.lt_succ_self _)
    have hl := he.1 _ _ hf.2.2.1
    have hr := he.1 _ _ hf.2.2.2
    have hu' (i) (hi : i < m) := hu i (Nat.lt_succ_of_lt hi)
    have shift_ok (b : Bool) (i) (hi : i < m) :
        (E.shift u m b i).Covers (D.shift f m b i) :=
      (hu' i hi).combine (he.2.2 i m hi (Nat.lt_succ_self _) b)
    have hv := hw.rotate hc.1 hc.2
    rw [Drive.scan,Drive.scan]
    exact gather_sound hv hc.1 hc.2 hf hl hr
      (ih he.restrict hu' (hv.aligned hf)) (ih he.restrict (shift_ok false) (hv.pos hl))
      (ih he.restrict (shift_ok true) (hv.neg hr))

end Drive

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
