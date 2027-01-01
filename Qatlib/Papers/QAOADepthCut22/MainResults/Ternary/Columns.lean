/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Fixed
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Combining verified subtrees and the first eight rows

The root contributes one site before the remaining scan starts.
Lengths through eight can therefore be checked directly using at
most seven recursive sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Checkpoint.Segment

/-- A completed equality for each of the three smaller scans yields
a single finite representation of their parent. -/
theorem assemble (s : Segment) (n : ℕ) {a b c : Record}
    (ha : (s.child n none).run n = a)
    (hb : (s.child n (some false)).run n = b)
    (hc : (s.child n (some true)).run n = c) :
    s.run (n+1) = s.combine n a b c := by
  rw [partition,ha,hb,hc]

end Checkpoint.Segment

namespace Printed

open Checkpoint

/-- A verified collection of smaller results suffices for the full row check. -/
theorem assembled {t : ℕ} {f : Record} (ht : t < 11) (he : (segment t).run t = f)
    (hv : table.Replays t (restore f)) : Checked t := by
  apply check ht
  rw [he]
  exact hv

private theorem first : Checked 0 := check (by decide) (by decide +kernel)
private theorem second : Checked 1 := check (by decide) (by decide +kernel)
private theorem third : Checked 2 := check (by decide) (by decide +kernel)
private theorem fourth : Checked 3 := check (by decide) (by decide +kernel)
private theorem fifth : Checked 4 := check (by decide) (by decide +kernel)
private theorem sixth : Checked 5 := check (by decide) (by decide +kernel)
private theorem seventh : Checked 6 := check (by decide) (by decide +kernel)
private theorem eighth : Checked 7 := check (by decide) (by decide +kernel)

/-- All guards and every complex entry in the first eight columns. -/
theorem first_eight (t : ℕ) (ht : t < 8) : Checked t := by
  interval_cases t
  · exact first
  · exact second
  · exact third
  · exact fourth
  · exact fifth
  · exact sixth
  · exact seventh
  · exact eighth

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
