/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.EntryE
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairedColors
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The missing normalization in the two arrows of Figure 4e

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


namespace Chain

/-- Physical vectors of the 13 displayed colors. -/
def state (e : Fin 3 ↪ Label m) (c : Fin 13) :=
  (data m).embed (paint (special e) table) (ket c)

/-- The blue and orange superposition has a factor 1/√2. -/
theorem middle (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) :
    uniform (classes (paint (special e) table) {1,7}) =
      (ρ 2:ℂ) • (state e 1 + state e 7) :=
  (realize e hm).double (by decide) rfl

/-- The accepted state is the normalized superposition of red and magenta. -/
theorem target (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) :
    uniform (pair e) = (ρ 2:ℂ) • (state e 0 + state e 3) := by
  rw [← positions]
  exact (realize e hm).double (i := 0) (j := 3) (by decide) rfl

/-- A literal unnormalized sum would not be a possible unitary output. -/
theorem literal (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) :
    ‖state e 1 + state e 7‖^2 = 2 ∧ ‖state e 0 + state e 3‖^2 = 2 :=
  ⟨(realize e hm).double_norm (i := 1) (j := 7) (by decide) rfl,
    (realize e hm).double_norm (i := 0) (j := 3) (by decide) rfl⟩

/-- Finite-size control of the physically normalized superposition. -/
theorem middle_transfer (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) {a : ℝ} (ha : Near 1 (m*a)) :
    leg (pair e) a (firstTime m 2 1) (start m) ((ρ 2:ℂ) • (state e 1 + state e 7)) ≤
      firstError m 2 1 (m*a) + 2*(ρ m * Real.sqrt 2) := by
  rw [← middle e hm]
  simpa only [Nat.cast_ofNat] using ((entry e hm).transfers ha 0).1

end Chain

end Qatlib.Papers.WongMultimark16.Search.Physical
