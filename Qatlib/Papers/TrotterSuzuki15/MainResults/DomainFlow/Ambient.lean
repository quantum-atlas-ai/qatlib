/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Invariant
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Execution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accuracy and exact length on the full Hilbert space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


open UniformSpace (Completion)
open SourceTermCount

/-- Inputs from the invariant domain with a specified uniform
height bound along the exact orbit. The closure is taken afterwards
in the full space, in its Hilbert norm. -/
def inputs (H : J → Operator D) (X : Flow D) (t y : ℝ) : Set (Completion D) :=
  {z | ∃ v : D, (v : Completion D) = z ∧ ∀ a ∈ Icc 0 t, ∀ i, ‖H i (X.act a v)‖ ≤ y}

variable [Nonempty J] {hs : List (Flow D)} {X : Flow D} {γ : J → J → J → ℝ}
  {U : ℝ → Gate (Completion D)} {t ε y B : ℝ}

/-- One complete-space list works uniformly on the norm closure
of all inputs with the chosen height bound. This includes limits
for which only domain approximants have been described. -/
theorem Invariant.uniform (h : Invariant hs X H γ) (hu : Generated X.gen U)
    (hB : RowBound γ B) (hB0 : 0 < B) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hl : 0 < hs.length) (k : ℕ) (hε : 0 < ε) (hyt : ε ≤ y*t) :
    let r := sourceSegments (k+1) hs.length B y t ε
    ∀ z ∈ closure (inputs H X t y), ‖U t z - product (execution hs k r t) z‖ ≤ ε := by
  let r := sourceSegments (k+1) hs.length B y t ε
  let P := product (execution hs k r t)
  let S := {z | ‖U t z - P z‖ ≤ ε}
  have hc : IsClosed S :=
    isClosed_le ((U t).continuous.sub P.continuous).norm continuous_const
  have he : inputs H X t y ⊆ S := by
    rintro _ ⟨v,rfl,hv⟩
    have ha := h.represents.accounted hB hB0 hv hy ht hl k hε hyt
    exact ha.2.2.2.1.physical hu
  exact fun _ hz => closure_minimal he hc hz

/-- At the height computed from v, the actual full-space list
works on v and every input within δ of its uniform height class.
The bound is charged once for the whole product, independently
of the number of intermediate pulses. -/
theorem Invariant.physical (h : Invariant hs X H γ) (hu : Generated X.gen U)
    (hB : 0 < rowMax γ) (v : D) (ht : 0 ≤ t) (hl : 0 < hs.length) (k : ℕ)
    (hε : 0 < ε) (hyt : ε ≤ height H (fun s => X.act s v) t * t) :
    let y := height H (fun s => X.act s v) t
    let r := sourceSegments (k+1) hs.length (rowMax γ) y t ε
    let w := execution hs k r t
    0 < r ∧ w.length = r*(2*hs.length*5^k) ∧
      (w.length : ℝ) ≤ 10*eq5Bound (k+1) hs.length (rowMax γ) y t ε +
        sourceMacroCount hs.length (k+1) ∧
      ‖U t (v : Completion D) - product w (v : Completion D)‖ ≤ ε ∧
      ∀ z ∈ closure (inputs H X t y), ∀ (w' : Completion D) (δ : ℝ), dist w' z ≤ δ →
        ‖U t w' - product w w'‖ ≤ ε + 2*δ := by
  obtain ⟨ha,hc⟩ := h.source_segments hB v ht hl k hε hyt
  have hy := height_nn (fun i => h.total.continuous i v) ht
  have hh := h.uniform hu (rowMax_bound γ) hB hy ht hl k hε hyt
  refine ⟨ha.1,execution_length _ _ _ _,?_,ha.2.2.2.1.physical hu,?_⟩
  · rw [execution,List.length_map]
    exact ha.2.2.2.2.trans_le hc
  exact fun z hz _ _ hd => perturbation _ _ (hh z hz) hd

/-- When the structure rows vanish, one actual physical block
works exactly on every vector of the completion. -/
theorem Invariant.exact_block (h : Invariant hs X H γ) (hu : Generated X.gen U)
    (hB : rowMax γ = 0) (ht : 0 ≤ t) (hl : 0 < hs.length) (k : ℕ) :
    U t = product (execution hs k 1 t) := by
  apply LinearIsometryEquiv.ext
  have he : (fun z => U t z) = fun z => product (execution hs k 1 t) z := by
    refine Completion.ext (U t).continuous (product _).continuous fun v => ?_
    have hh := (h.represents.commuting hB v ht hl k).physical hu
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  exact congrFun he

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
