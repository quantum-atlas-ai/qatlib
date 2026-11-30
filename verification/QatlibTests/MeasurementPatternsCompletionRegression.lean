/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.Qubit
public import QatlibTests.MeasurementNetworkLOCCRegression
public import QatlibTests.MbqcCausalGraphNextRegression

@[expose] public section

open Qatlib.Foundations.PureStateMath

/-!
# Measurement Patterns Wiring Entry

This wiring entry contains no assertions of its own; it aggregates other strict
regression modules into the root test suite so the whole-project axiom audit
sees their declarations, while the underlying construction package remains
pending and the import wiring carries no mathematical completion evidence. -/
set_option autoImplicit false
