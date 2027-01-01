/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Ninth
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Tenth
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Equal
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Positive
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Negative
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Readout
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The fixed eleven-layer witness in Table 4

At the printed angles the coefficient in Eq. (3.11) is strictly
above the 2/π benchmark in Fig. 3. Its value rounds to 0.6408.
The result certifies this point and gives no global optimality claim.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message Hyper.Padding

namespace Printed

/-- The three partitions of the last folded scan jointly verify its
complete output. -/
theorem eleventh : Checked 10 := by
  refine assembled (by decide)
    ((segment 10).assemble 9 equalPair_eq positivePair_eq negativePair_eq) ?_
  decide +kernel

/-- All elementary guards and every checked coordinate of every column. -/
theorem replay (t : ℕ) (ht : t < 11) : table.Valid t ∧ table.Replays t (table.root t) := by
  by_cases h : t < 8
  · exact first_eight t h
  have e : t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases e with rfl|rfl|rfl
  · exact ninth
  · exact tenth
  · exact eleventh

/-- The previously conditional twenty-two coordinate bounds all hold
at the four-place inputs from PDF page 38. -/
theorem row_enclosed : rowEnclosed := enclosure replay

/-- A point enclosure between consecutive multiples of 10⁻²¹. -/
theorem coefficient :
    640799902227099789324/1000000000000000000000 ≤ (nuPInf tableBeta tableGamma).re ∧
    (nuPInf tableBeta tableGamma).re ≤ 640799902227099789325/1000000000000000000000 :=
  scalar_interval replay

/-- Four-place rounding of the fixed-angle value in the scale of Table 1. -/
theorem rounded : ⌊10000 * (nuPInf tableBeta tableGamma).re + 1/2⌋₊ = 6408 := by
  obtain ⟨hl,hu⟩ := table_margin row_enclosed
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ 10000 * (nuPInf tableBeta tableGamma).re + 1/2)).2
  norm_num
  constructor <;> linarith

/-- A strict lower bound on the amount by which the coefficient at the
printed point exceeds the comparison constant. -/
theorem gap :
    418012985951/100000000000000 < (nuPInf tableBeta tableGamma).re - 2/Real.pi := by
  have h : (2:ℝ)/Real.pi < 6366197723675814/10000000000000000 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d20]
  linarith only [coefficient.1,h]

/-- The achieved value exceeds the benchmark without any hypothesis
on the reported optimizer. -/
theorem above : 2/Real.pi < (nuPInf tableBeta tableGamma).re := by
  linarith only [gap]

/-- A value above 2/π is achievable at every fixed depth at least eleven. -/
theorem deeper {n : ℕ} (hn : 11 ≤ n) :
    ∃ b g : Fin n → ℝ, 2/Real.pi < (nuPInf b g).re :=
  above_threshold hn tableBeta tableGamma above

open Circuit Filter Topology SimpleGraph
open Qatlib.Foundations.QueryWordCore.Circuit

/-- For every fixed depth at least eleven the padded angles give the
strict expected cut inequality on all sufficiently high degree regular
graphs with the stated girth and at least one edge. -/
theorem expected_cut {n : ℕ} (hn : 11 ≤ n) :
    ∃ b g : Fin n → ℝ, nuPInf b g = nuPInf tableBeta tableGamma ∧
      ∀ᶠ D : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {u v : V}
      (_ : LargeGirth G n) (_ : G.IsRegularOfDegree (D+1)) (_ : G.Adj u v),
      let ψ := Run 1 (fullWord D G.edgeFinset n b g) (plus V)
      1/2 + (2 / Real.pi) / Real.sqrt D <
        (∑ x, ‖ψ x‖^2 * cut G.edgeFinset x) / G.edgeFinset.card :=
  table_transfer hn (table_margin row_enclosed).1

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
