/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Periodic
public import Qatlib.Papers.QAOAOrig14.MainResults.Program
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Free controls and the bounded circuit of Equations (1)–(8)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}
namespace Optimization

open Qatlib.Foundations.QueryWordCore.Circuit
open Schedule

/-- The p mixer coordinates followed by the p phase coordinates use
exactly 2p real input registers, including at depth zero. -/
def controls (p : ℕ) : (Fin (2*p) → ℝ) ≃ Angles p :=
  let e : Fin p ⊕ Fin p ≃ Fin (2*p) :=
    finSumFinEquiv.trans (finCongr (two_mul p).symm)
  (Equiv.arrowCongr e.symm (Equiv.refl ℝ)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Every pair of unrestricted vectors has a unique flat representation. -/
theorem controls_unique (a : Angles p) : ∃! x, controls p x = a :=
  ⟨(controls p).symm a,(controls p).apply_symm_apply a,fun _ h =>
    (controls p).injective (h.trans ((controls p).apply_symm_apply _).symm)⟩

variable [DecidableEq I] (C : Clauses V I)

/-- A vector of 2p controls produces the same measurement law as a bounded
schedule using the stated depth, gate budget and local supports. -/
theorem controls_run {k : ℕ} (hk : ∀ i, (C.wires i).card ≤ k)
    (x : Fin (2*p) → ℝ) :
    let a := controls p x
    let b := reduce a.1 a.2
    let L := C.program p b.1 b.2
    b ∈ box p ∧
      Runs (max 1 k) L (circuit p b.1 b.2 C.cost)
        (Fintype.card I * p + p) (p * (Fintype.card I + Fintype.card V)) ∧
      ∀ z, ‖Run 1 (word L) (plus V) z‖^2 = probability a.1 a.2 C.cost z := by
  intro a b L
  refine ⟨reduce_mem _ _,C.program_runs hk _ _,fun z => ?_⟩
  exact ((C.program_output b.1 b.2).2.2.2 z).trans (reduce_probability C a.1 a.2 z)

end Optimization

end Qatlib.Papers.QAOAOrig14.MainResults
