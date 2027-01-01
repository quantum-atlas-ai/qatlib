/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Checkpoint

@[expose] public section

/-!
# One verified evaluation of every elementary coefficient

The expensive elementary functions are stored as a triangular array
of natural numbers. Reading any valid prefix of this array gives the
same frame as invoking the directed factors inside the recursive scan.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Checkpoint

/-- At site j store the rotation, damping and the j directed fields. -/
abbrev Line := Cell × Cell × Cell × List Group

/-- The finite table of rotation and interaction coefficients. -/
abbrev Coefficients := List Line

/-- Serialize one site. -/
def line (T : Table) (j : ℕ) : Line :=
  (store (T.drive.c j),store (T.drive.s j),store (T.initial j).l,
   (List.range j).map fun i =>
    let x := T.factor i j
    (store x.c,store x.s,store x.l,store x.r))

/-- The complete array for a given number of sites. -/
def coefficients (T : Table) (p : ℕ) : Coefficients :=
  (List.range p).map (line T)

/-- Locate the site j in the coefficient array. -/
def atLine (C : Coefficients) (j : ℕ) := C[j]?.getD default

/-- Restore an interaction, for either mismatch orientation. -/
def factor (C : Coefficients) (i j : ℕ) (b : Bool) : Field Ball :=
  let v := (atLine C j).2.2.2[i]?.getD default
  let f : Field Ball := ⟨load v.1,load v.2.1,load v.2.2.1,load v.2.2.2⟩
  if b then f.reverse else f

/-- Restore the three kinds of coefficients used by the scan. -/
def drive (C : Coefficients) : Drive Ball :=
  ⟨fun i => load (atLine C i).1,fun i => load (atLine C i).2.1,
    fun x => x.divide 2,factor C⟩

/-- Restore the fields on the initial chain. -/
def initial (C : Coefficients) (i : ℕ) : Field Ball :=
  let g := load (atLine C i).2.2.1
  ⟨1,0,g,g⟩

/-- Restore the outgoing boundary at the top of a scan. -/
def top (C : Coefficients) (t : ℕ) : Four Ball :=
  Four.plus (-((drive C).s t * (initial C t).l))

/-- The scan on stored coefficients, before any partition is applied. -/
def root (C : Coefficients) (t : ℕ) :=
  (drive C).scan t ((drive C).shift (initial C) t false) (top C t)

variable (T : Table) {p m i j : ℕ}

private theorem at_line (hj : j < p) :
    atLine (coefficients T p) j = line T j := by
  simp [atLine,coefficients,hj]

private theorem factor_eq (hi : i < j) (hj : j < p) (b : Bool) :
    (drive (coefficients T p)).link i j b = T.drive.link i j b := by
  simp [drive,factor,at_line T hj,line,hi,load_store,Table.drive]

private theorem c_eq (hi : i < p) : (drive (coefficients T p)).c i = T.drive.c i := by
  simp only [drive,at_line T hi,line,load_store]

private theorem s_eq (hi : i < p) : (drive (coefficients T p)).s i = T.drive.s i := by
  simp only [drive,at_line T hi,line,load_store]

private theorem initial_eq (hi : i < p) : initial (coefficients T p) i = T.initial i := by
  simp only [initial,at_line T hi,line,load_store]
  rfl

private theorem scan_eq (hm : m ≤ p) {u v : ℕ → Field Ball}
    (he : ∀ i < m, u i = v i) (w : Four Ball) :
    (drive (coefficients T p)).scan m u w = T.drive.scan m v w := by
  induction m generalizing u v w with
  | zero => rfl
  | succ m ih =>
    have lt : m < p := hm
    have hs (b : Bool) (i : ℕ) (hi : i < m) :
        (drive (coefficients T p)).shift u m b i = T.drive.shift v m b i := by
      rw [Drive.shift,Drive.shift,he i (Nat.lt_succ_of_lt hi),factor_eq T hi lt b]
    rw [Drive.scan,Drive.scan,c_eq T lt,s_eq T lt,he m (Nat.lt_succ_self _)]
    rw [ih lt.le (fun i hi => he i (Nat.lt_succ_of_lt hi)),ih lt.le (hs false),ih lt.le (hs true)]
    rfl

/-- Coefficient reuse changes no component of a prefix result. -/
theorem root_eq (hm : m < p) : root (coefficients T p) m = T.root m := by
  have ht : top (coefficients T p) m = Four.plus (T.kick m) := by
    rw [top,s_eq T hm,initial_eq T hm]
    rfl
  rw [root,ht]
  apply scan_eq T hm.le
  intro i hi
  rw [Table.shifted,Drive.shift,Drive.shift,initial_eq T (hi.trans hm),factor_eq T hi hm]

end Checkpoint

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
