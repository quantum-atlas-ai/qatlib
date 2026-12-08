/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MUBShadowWC23.BiasedEndpoint
public import Qatlib.Papers.MUBShadowWC23.PauliExample
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Consumers of the uniform reconstruction and support-one boundary

The uniform examples apply the outcome map to a measured projector and
evaluate its six qubit Born records. The biased example tests the
one-dimensional support parameter in a two-dimensional register.
-/

namespace QatlibTests.MubShadowWC23

open Qatlib.Papers.MUBShadowWC23
open scoped BigOperators

/-- A measured qubit projector has unweighted channel numerator equal to itself plus the identity. -/
theorem projector_numerator (frame : UniformChannel.MubProjectors 2)
    (basis : Fin 3) (outcome : Fin 2) :
    UniformChannel.numerator frame (frame.atom basis outcome) = frame.atom basis outcome + 1 :=
  UniformChannel.numerator_atom frame (by decide) basis outcome

/-- At support one the prescribed basis probability cannot be reached by finite bias. -/
theorem qubit_support_one :
    ¬ ∃ bias : ℝ, -1 < bias ∧ BiasedEndpoint.favoredMass 2 bias = 1 :=
  BiasedEndpoint.support_one_no_finite_bias (by norm_num)

/-- The maximally mixed qubit and the Z observable give centered variance three. -/
theorem measured_qubit_variance :
    (∑ b : Fin 3, ∑ j : Fin 2, PauliExample.jointMass b j * (PauliExample.zScore b j) ^ 2) -
      (∑ b : Fin 3, ∑ j : Fin 2, PauliExample.jointMass b j * PauliExample.zScore b j) ^ 2 = 3 :=
  PauliExample.qubit_z_variance

end QatlibTests.MubShadowWC23
