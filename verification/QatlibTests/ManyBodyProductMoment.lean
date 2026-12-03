/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ManyBodyLearn21.GroundLearning.ProductShadowMoments
import Mathlib.Tactic.NormNum

@[expose] public section

/-! An ordinary consumer of the product-state Pauli moment bound. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.ManyBodyLearn21
open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator

/-- On the two-qubit maximally mixed product state the actual tensor Pauli
snapshot has matrix second-moment norm at most nine. -/
theorem two_qubit_second_moment :
    let ρ : Fin 2 → Operator 2 := fun _ => mixedQubit
    let law := tensorPauliLaw 2 (tensorPauliProduct 2 ρ)
      (tensor_product_density 2 ρ (fun _ => mixed_qubit_density))
    ‖∑ o : Fin 2 → Fin 3 × Bool, (law.prob o : ℂ) • tensorPauliSnapshot 2 o ^ 2‖ ≤ 9 := by
  exact (product_input_snapshot_moment_le 2 (fun _ => mixedQubit) (fun _ => mixed_qubit_density)).trans
    (by norm_num)

/-- For any physical two-qubit density the actual centered Born snapshot
has Euclidean operator norm at most five. -/
theorem two_qubit_centered_radius (ρ : Operator 4) (hρ : IsDensityOperator ρ)
    (o : Fin 2 → Fin 3 × Bool) :
    ‖tensorPauliSnapshot 2 o -
      (∑ w : Fin 2 → Fin 3 × Bool, ((tensorPauliLaw 2 ρ hρ).prob w : ℂ) •
        tensorPauliSnapshot 2 w)‖ ≤ 5 :=
  (tensor_born_snapshot_centered_radius 2 ρ hρ o).trans (by norm_num)

end QatlibTests.ManyBodyLearn21
