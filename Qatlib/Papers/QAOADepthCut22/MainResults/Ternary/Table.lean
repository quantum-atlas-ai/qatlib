/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Propagation

@[expose] public section

/-!
# Interval tables for a fixed set of printed angles

Index i of the angle data is zero based. Row t of the numerical
transcript means the response of the first t layers, so the interaction
between i and j reads the earlier answer stored at (j,i).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Field

/-- Reverse the sign of the induced field. -/
def reverse {A : Type} [Neg A] (f : Field A) : Field A := ⟨f.c,-f.s,f.r,f.l⟩

theorem Covers.reverse {x : Field Ball} {u : Field ℝ} (h : x.Covers u) :
    x.reverse.Covers u.reverse :=
  ⟨h.1,h.2.1.neg,h.2.2.2,h.2.2.1⟩

end Field

/-- An interval transcript. The zero row is empty. Only entries with
r strictly less than t are read at row t. -/
structure Table where
  /-- The printed mixer angles, as intervals. -/
  beta : ℕ → Ball
  /-- The printed phase angles, as intervals. -/
  gamma : ℕ → Ball
  /-- Previous answers, indexed by prefix length and then by row. -/
  value : ℕ → ℕ → Ball × Ball

namespace Table

variable (T : Table)

/-- Twice the mixer angle. -/
def angle (i : ℕ) := (T.beta i).times 2

/-- Exponent of the equal diagonal damping factors. -/
def decay (i : ℕ) := -((T.gamma i * T.gamma i).times 2)

/-- The two real exponents used for the directed coupling. -/
def phase (i j : ℕ) :=
  let k := -((T.gamma j * T.gamma i).times 4)
  let a := T.value j i
  (k*a.1,k*a.2)

/-- Enclose both orientations by a single call to each of three elementary functions. -/
def factor (i j : ℕ) : Field Ball :=
  let v := T.phase i j
  let q := v.2.circular
  ⟨q.1,q.2,v.1.exponential,(-v.1).exponential⟩

/-- Directed factors and rotations read by the numerical scan. -/
def drive : Drive Ball where
  c i := (T.angle i).circular.1
  s i := (T.angle i).circular.2
  half x := x.divide 2
  link i j d := if d then (T.factor i j).reverse else T.factor i j

/-- Before the scan, no phase has been induced on the aligned pair. -/
def initial (i : ℕ) : Field Ball :=
  let e := (T.decay i).exponential
  ⟨1,0,e,e⟩

/-- The two unmatched terminal orientations have already been combined. -/
def kick (i : ℕ) := -(T.drive.s i * (T.initial i).l)

/-- The terminal orientation induces the first nontrivial field. -/
def shifted (t : ℕ) := T.drive.shift T.initial t false

/-- Exactly one scan for each new row. -/
def root (t : ℕ) := T.drive.scan t (T.shifted t) (Four.plus (T.kick t))

/-- Reconstitute an entry of row t+1 from the shorter row and the
outputs of the new scan. -/
def merge (t : ℕ) (q : Frame Ball) (r : ℕ) : Ball × Ball :=
  let c := T.drive.c t
  let z := T.value t r
  let x := q.entry r
  if r = t then (c.trim,(T.kick t*(q.dual.u+q.dual.d)).trim) else
    ((c*z.1+x.1).trim,(c*z.2+x.2).trim)

/-- Bounds checked before a row is used. -/
def Valid (t : ℕ) : Prop :=
  (T.angle t).small ∧ (T.decay t).small ∧
    ∀ i : Fin t, (T.phase i t).1.small ∧ (T.phase i t).2.small

instance (t : ℕ) : Decidable (T.Valid t) := by unfold Valid; infer_instance

/-- Local equality test for the supplied transcript. -/
def Replays (t : ℕ) (q : Frame Ball) : Prop :=
  ∀ r : Fin (t+1), T.value (t+1) r = T.merge t q r

instance (t : ℕ) (q : Frame Ball) : Decidable (T.Replays t q) := by
  unfold Replays
  infer_instance

end Table

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
