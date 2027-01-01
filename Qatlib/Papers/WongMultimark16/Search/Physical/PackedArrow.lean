/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TableOne
public import Qatlib.Papers.WongMultimark16.Search.Physical.PairPacked
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The g to b arrow for the fully marked clique and the extra vertex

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


/-- The physical uniform state on a single clique. -/
theorem uniform_club (i : Label m) : uniform (rows {i}) = club i := by
  ext1 v
  simp [uniform,rows_card,ind_at,in_rows,club_at]

namespace PackedDiagram

/-- The normalized b cell differs from the target clique by one position. -/
theorem b_distance (e : Fin 2 ↪ Label m) (hm : 3 ≤ m) :
    ‖club (e 0) - (data m).embed (paint (special e) table) (ket 1)‖ ≤ 2*ρ m := by
  have h := realize e hm
  have hb : (classes (paint (special e) table) {1}).card = m-1 := by
    rw [h.event_size]
    simp [data,Diagram.size]
  have hs : classes (paint (special e) table) {1} ⊆ rows {e 0} := by
    intro v hv
    have hc : paint (special e) table v = 1 := by simpa [classes] using hv
    have he := h.2.2.1 v
    rw [hc,Function.comp_apply] at he
    have hid : ∀ j, grouping j = j := by decide
    rw [hid] at he
    change special e v.1 = 0 at he
    exact in_rows.mpr (Finset.mem_singleton.mpr ((special_eq e 0 v.1).mp he))
  have hd := active_distance (R := {e 0}) (q := 1) (by simp) hs
    (by omega) (by rw [hb,rows_card]; simp; omega)
  rw [h.basis]
  simpa only [uniform_club,Nat.cast_one,Real.sqrt_one,mul_one] using hd

/-- Starting in g instead of the exact uniform state costs only O(1/√M).
The measured b cell excludes the marked endpoint used by the extra bridge. -/
theorem arrow (e : Fin 2 ↪ Label m) (hm : 3 ≤ m) (γ : ℝ) :
    leg (packed (e 0) (lastMark e)) γ (Real.pi/2*Real.sqrt m)
      ((data m).embed (paint (special e) table) (ket 6))
      ((data m).embed (paint (special e) table) (ket 1)) ≤
      2*(ρ m * Real.sqrt (2*((1:ℝ)+1))) + (fullError m γ + 2*ρ m) := by
  have h := realize e hm
  have hg : (classes (paint (special e) table) {6}).card = (m-1)*(m-1-1) := by
    rw [h.event_size]
    simp [Diagram.size,data]
    omega
  have hi := bulk_distance (q := 1) hm hg
  rw [norm_sub_rev,← h.basis,Nat.cast_one] at hi
  have he : (lastMark e).1 ≠ e 0 := e.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
  exact propagate (generator_hermitian _ _) _ hi
    (endpoint _ _ (full_pulse (by omega) he γ) (b_distance e hm))

end PackedDiagram

end Qatlib.Papers.WongMultimark16.Search.Physical
