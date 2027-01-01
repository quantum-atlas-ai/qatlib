/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FullWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit infinite sequence implementing the diagram of Figure 6b

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The extra marked vertex is opposite a marked vertex in the full row. -/
def extra (hm : 0 < m) : Vertex m :=
  ⟨⟨1,by omega⟩,0,by intro he; have h := congrArg Fin.val he; exact Nat.zero_ne_one h⟩

/-- The extra vertex belongs to a different complete graph. -/
theorem extra_out (hm : 0 < m) : (extra hm).1 ≠ 0 := by
  intro he
  have h := congrArg Fin.val he
  exact Nat.one_ne_zero h

/-- Number the full clique zero and use the bridge from clique one. -/
def figureSixB (m : ℕ) := if hm : 0 < m then packed 0 (extra hm) else ∅

/-- The instance has the correct size and the extra vertex is the reverse
of a marked vertex from the complete row. -/
theorem sixB_support (hm : 0 < m) :
    (figureSixB m).card = m+1 ∧ extra hm ∈ figureSixB m ∧
    Simplex.flip (extra hm) ∈ rows {0} ∧ rows {0} ⊆ figureSixB m := by
  rw [figureSixB,dite_eq_left hm,packed_card (extra_out hm)]
  exact ⟨rfl,Finset.mem_insert_self _ _,in_rows.mpr (Finset.mem_singleton_self _),
    Finset.subset_insert _ _⟩

/-- Success for every rate throughout the enlarged window. -/
theorem sixB_success {g : ℕ → ℝ} (hg : FullTuned g) :
    Tendsto (fun m => chance (figureSixB m) (walk (generator (figureSixB m) (g m))
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) := by
  apply packed_success _ hg
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact ⟨0,extra hm,extra_out hm,dite_eq_left hm⟩

/-- Success at the tabulated rate. -/
theorem sixB_table :
    Tendsto (fun m => chance (figureSixB m) (walk (generator (figureSixB m) (1+3/m))
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) :=
  sixB_success (full_family 3)

/-- Counterexample to necessity on the very same graph sequence. -/
theorem sixB_counterexample :
    Tendsto (fun m => chance (figureSixB m) (walk (generator (figureSixB m) 1)
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) ∧
    ¬ Tendsto (fun m : ℕ => (m:ℝ)*Real.sqrt m*(1-(1+3/(m:ℝ)))) atTop (𝓝 0) :=
  ⟨sixB_success full_one,printed_full_window_fails⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
