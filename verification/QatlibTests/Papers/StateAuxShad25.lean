/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.StateAuxShad25.BellReadout

/-! # The fixed two-register Bell measurement law -/

@[expose] public section
namespace QatlibTests.StateAuxShad25

open Qatlib.Papers.StateAuxShad25.BellReadout

set_option autoImplicit false
set_option warningAsError true

/-- Consume Proposition 4.3 through its ordinary published Dev module. -/
theorem use_bell_law : BellProbabilityLaw := bell_probability_law

/-- Consume the actual one-qubit dimension check for the extra identity in Eq. (13). -/
theorem use_dimensions :
    Fintype.card (Qatlib.Foundations.PureStateMath.Reg 1 ×
      Qatlib.Foundations.PureStateMath.Reg 1) = 4 ∧
    Fintype.card ((Qatlib.Foundations.PureStateMath.Reg 1 ×
      Qatlib.Foundations.PureStateMath.Reg 1) ×
      Qatlib.Foundations.PureStateMath.Reg 1) = 8 :=
  ⟨cnot_pair_dimension, extra_identity_dimension⟩

end QatlibTests.StateAuxShad25
end
