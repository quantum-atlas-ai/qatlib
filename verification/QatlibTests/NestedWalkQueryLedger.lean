module

import Qatlib.Papers.NestedQWalk12.QueryCompiler.ChargedNestedChecking

/-!
# Nested walk query ledger

The finite instance charges cache setup once and counts both passes of each
inner check, including adjoint queries.
-/

namespace QatlibTests.NestedWalkQueryLedger

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Papers.NestedQWalk12.QueryCompiler
open Qatlib.Papers.NestedQWalk12.WalkFramework

abbrev Register := CacheRegister Bool Bool Bool

/-- Two outer rounds charge setup once and each inner check twice. -/
theorem nonempty_schedule_query_count :
    adjointQueryCount (nestedSearchWord (U := Bool) (V := Bool) (D := Bool)
      [.forward] [.forward] [.backward] [.forward] 2 3 2 4) = 47 := by
  rw [nested_search_word_query_count]
  rfl

/-- A check with no oracle calls still contains its fixed answer phase. -/
theorem empty_check_gate_count :
    adjointGateCount (cachedCheckWord ([] : List (AdjointStep Register))) = 1 :=
  (cached_check_word_cost ([] : List (AdjointStep Register))).2

end QatlibTests.NestedWalkQueryLedger
