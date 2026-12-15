/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.QmaCompleteness.HistoryHam.QmaCompletenessDefs
public import Qatlib.Concepts.Query.Classes.QmaCompleteness.HistoryHam.SpectralForrelation

@[expose] public section

/-!
# QMA completeness interface

This module imports the local Hamiltonian completeness definitions and spectral-forrelation
development for the history-Hamiltonian namespace. It provides an import interface without
introducing additional declarations. Related mathematical background is given in
[KempeKitaevRegev2006].

## References

* [Kempe et al., 2006][KempeKitaevRegev2006]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Concepts.QmaCompleteness.HistoryHam

open Matrix
open scoped BigOperators

set_option maxHeartbeats 800000
set_option autoImplicit false
open scoped BigOperators Classical
open Matrix

open Matrix
open scoped BigOperators

open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib

end Qatlib.Concepts.QmaCompleteness.HistoryHam
