module

import Qatlib.Concepts.FiniteLattice.ShellBounds.LongRangeLatticeShells
import Qatlib.Concepts.FiniteLattice.ManhattanPaths.LongRangeManhattanPath

/-! Consumers of shell cardinalities and coordinate-first paths in finite cubes. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FiniteLattice

example {d L : Nat} (center : LatticeSite d L) (radius : Nat) (positive : 0 < radius) :
    (latticeShell center radius).card ≤ (2 * radius + 1) ^ d - (2 * radius - 1) ^ d :=
  latticeShell_card_le center radius positive

example {d L : Nat} (source target : LatticeSite d L) :
    (manhattanPath source target).length = latticeL1Distance source target + 1 :=
  manhattanPath_length source target

example {d L : Nat} (site : LatticeSite d L) :
    manhattanPath site site = [site] :=
  manhattanPath_self site

#check manhattanPath_adjacent_steps
#check manhattanPath_nodup
