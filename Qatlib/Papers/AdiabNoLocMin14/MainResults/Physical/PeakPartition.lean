/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GraphOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A test for disconnected sets of weak local maxima

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


omit [Fintype V] [DecidableEq V] in
/-- Every label constant along adjacent maxima is constant on each component of maxima. -/
theorem peak_partition {A : Type} (label : V → A)
    (h : ∀ i j, IsLocalMax G ψ i → IsLocalMax G ψ j → G.Adj i j → label i = label j)
    (hs : IsSinglePeaked G ψ) (hx : IsLocalMax G ψ x) (hy : IsLocalMax G ψ y) :
    label x = label y := by
  have aux {p q : {i : V // IsLocalMax G ψ i}}
      (w : (G.induce {i | IsLocalMax G ψ i}).Walk p q) : label p.val = label q.val := by
    induction w with
    | nil => rfl
    | @cons i j _ ha _ ih => exact (h i j i.property j.property ha).trans ih
  exact aux (hs ⟨x,hx⟩ ⟨y,hy⟩).some

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
