/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Columns
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Readout

@[expose] public section

/-!
# Checking the other printed rows with the same interval verifier

Each depth has its own list of angle pairs. These are distinct from the
shorter prefixes of a longer run. The input numerators here come from
PDF page 38, and the rounded readout targets from PDF page 13.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Checkpoint

namespace Short

/-- The printed mixer numerators for the separate rows of Table 4. -/
def betaDigits : ℕ → List ℕ
  | 2 => [4960,2690]
  | 3 => [5500,3675,2109]
  | 4 => [5710,4176,3028,1729]
  | 5 => [5899,4492,3559,2643,1486]
  | 6 => [6004,4670,3880,3176,2325,1291]
  | 7 => [6085,4810,4090,3534,2857,2080,1146]
  | 8 => [6151,4906,4244,3780,3224,2606,1884,1030]
  | 9 => [6196,4973,4354,3956,3481,2973,2390,1717,934]
  | 10 => [6235,5029,4437,4092,3673,3246,2758,2208,1578,855]
  | _ => []

/-- The printed phase numerators for the separate rows of Table 4. -/
def gammaDigits : ℕ → List ℕ
  | 2 => [3817,6655]
  | 3 => [3297,5688,6406]
  | 4 => [2949,5144,5586,6429]
  | 5 => [2705,4804,5074,5646,6397]
  | 6 => [2528,4531,4750,5146,5650,6392]
  | 7 => [2383,4327,4516,4830,5147,5686,6393]
  | 8 => [2268,4162,4332,4608,4818,5179,5717,6393]
  | 9 => [2172,4020,4187,4438,4592,4838,5212,5754,6398]
  | 10 => [2089,3902,4066,4305,4423,4604,4858,5256,5789,6402]
  | _ => []


/-- Four-place readout targets of the first eleven rows of Table 1. -/
def target (p : ℕ) :=
  [0,3033,4075,4726,5157,5476,5721,5915,6073,6203,6314,6408][p]?.getD 0

/-- Decode a list of mixer angles as exact rational radians. -/
def beta (p : ℕ) (i : Fin p) : ℝ :=
  (((betaDigits p)[i.val]?.getD 0 : ℕ):ℝ)/10000

/-- Decode a list of phase angles as exact rational radians. -/
def gamma (p : ℕ) (i : Fin p) : ℝ :=
  (((gammaDigits p)[i.val]?.getD 0 : ℕ):ℝ)/10000

/-- A triangular array of complex enclosures. -/
abbrev Rows := List (List (Cell × Cell))

/-- Reconstruct a table from a finite array of enclosures. -/
def table (p : ℕ) (r : Rows) : Table where
  beta i := Ball.ratio ((betaDigits p)[i]?.getD 0) 10000
  gamma i := Ball.ratio ((gammaDigits p)[i]?.getD 0) 10000
  value t i :=
    let y := ((r[t]?.getD [])[i]?.getD default)
    (load y.1,load y.2)

/-- Produce candidate integer rows. The verification theorem takes
arbitrary rows and independently checks all entries. -/
def calculate (p : ℕ) : ℕ → Rows
  | 0 => [[]]
  | t+1 =>
    let r := calculate p t
    let x := table p r
    let f := root (coefficients x (t+1)) t
    r ++ [(List.range (t+1)).map fun i =>
      let y := x.merge t f i
      (store y.1,store y.2)]

/-- A finite candidate for all of the row and coefficient tests. -/
abbrev Data := Rows × Coefficients

/-- Generate a candidate without presuming that it passes any test. -/
def propose (p : ℕ) : Data :=
  let r := calculate p p
  (r,coefficients (table p r) p)

/-- A row is checked independently of the way its candidate was generated. -/
def Step (p : ℕ) (x : Data) (t : ℕ) :=
  (table p x.1).Valid t ∧
    (table p x.1).Replays t (restore ((beginAt x.2 t).run t))

instance (p : ℕ) (x : Data) (t : ℕ) : Decidable (Step p x t) := by
  unfold Step
  infer_instance

/-- Substitute an independently verified partition into a row test. -/
theorem partition {p t : ℕ} {x : Data} {s : Record}
    (he : (beginAt x.2 t).run t = s)
    (hh : (table p x.1).Valid t ∧ (table p x.1).Replays t (restore s)) :
    Step p x t := by
  unfold Step
  rw [he]
  exact hh

/-- The target tolerance is 49 millionths, strictly inside a rounding cell. -/
def Fits (v : Ball) (q : ℕ) : Prop :=
  49 ≤ 100*q ∧
  (v.n+v.r)*1000000+(100*q-49)*Ball.unit ≤ v.p*1000000 ∧
  (v.p+v.r)*1000000 ≤ v.n*1000000+(100*q+49)*Ball.unit

instance (v : Ball) (q : ℕ) : Decidable (Fits v q) := by unfold Fits; infer_instance

private theorem round_of_fits {v : Ball} {a : ℝ} {q : ℕ}
    (hx : v.Holds a) (h : Fits v q) :
    ⌊10000*a+1/2⌋₊ = q := by
  have hb := hx.bounds (100*q-49) (100*q+49) 1000000 (by decide) h.2.1 h.2.2
  rw [Nat.cast_sub h.1] at hb
  push_cast at hb
  have hp : (0:ℝ) ≤ q := by positivity
  apply (Nat.floor_eq_iff (by linarith)).2
  constructor <;> linarith

private theorem angles (p : ℕ) (x : Data) :
    (table p x.1).Angles (Input.physical (beta p) (gamma p)) p := by
  intro i hi
  have hb := Ball.holds_ratio ((betaDigits p)[i]?.getD 0) 10000 (by decide)
  have hg := Ball.holds_ratio ((gammaDigits p)[i]?.getD 0) 10000 (by decide)
  simp only [Input.physical,dite_eq_left hi,beta,gamma]
  rw [Nat.cast_ofNat] at hb hg
  exact ⟨hb,hg⟩

/-- The precise rounding claim at an independently prescribed short row. -/
def Rounded (p : ℕ) :=
  ⌊10000*(nuPInf (beta p) (gamma p)).re+1/2⌋₊ = target p

/-- Guarded replays and a checked coefficient array imply correct
rounding of the objective from the original moment matrix. -/
theorem certify (p : ℕ) (x : Data)
    (hx : x.2 = coefficients (table p x.1) p)
    (hc : ∀ t < p, Step p x t)
    (hr : Fits ((table p x.1).scalar p) (target p)) :
    Rounded p := by
  apply round_of_fits _ hr
  exact Table.scalar_holds _ _ (angles p x) fun t ht =>
    ⟨(hc t ht).1,checked hx ht (hc t ht).2⟩

end Short

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
