/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Prescribing the exact structure norm without changing the active pair
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

variable {d : ℕ} {B : ℝ} {γ : Index d → Index d → Index d → ℝ}

/-- All coefficient rows in a basis are uniquely determined
by the algebraic operator identities. -/
theorem unique_row (hd : 0 < d) (hb : 0 < B) {u v : Index d → ℝ}
    (h : decode (family d B) u = decode (family d B) v) : u = v := by
  have he : decode (family d B) (u-v) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (funext fun j =>
    Fintype.linearIndependent_iff.mp (independent hd hb) (u-v) he j)

/-- The active pair realizes an entire row of absolute sum B.
Consequently any set of structure constants satisfying (1) for
this basis has maximum row sum at least B. -/
theorem row_lower (hd : 0 < d) (hb : 0 < B)
    (hg : ∀ i j, decode (family d B) (γ i j) = ad (family d B i) (family d B j)) :
    B ≤ rowMax γ := by
  let i : Index d := some ⟨1,by omega⟩
  have he : γ none (some 0) = Pi.single i B := by
    apply unique_row hd hb
    rw [hg]
    have hm : ad (family d B none) (family d B (some 0)) = B • family d B i :=
      step_eq hb (0 : Fin (d+1)) hd
    rw [hm]
    simp [decode_apply,Pi.single_apply]
  have hh := rowMax_bound γ none (some 0)
  rw [he] at hh
  simpa [Pi.single_apply,apply_ite abs,abs_of_pos hb] using hh

/-- The actual maximum in (6) can be assigned any positive
value while both active directions and the true target remain
unchanged. This holds with linearly independent generators. -/
theorem prescribed (hd : 0 < d) (hb : 0 < B) :
    ∃ γ, Presentation (summands (d+1)) (family d B) γ ∧ rowMax γ = B := by
  have h (i j : Index d) := row hb i j
  unfold Row at h
  choose γ hg hr using h
  have hm : RowBound γ B := hr
  refine ⟨γ,⟨?_,?_,fun i j => (hg i j).symm⟩,
    le_antisymm hm.rowMax_le (row_lower hd hb hg)⟩
  · intro g h
    simp only [summands,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨none,rfl⟩
    exact ⟨some 0,(second d B).symm⟩
  intro i
  obtain ⟨g,he⟩ := groups d B i
  rw [← he]
  exact g.skew

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
