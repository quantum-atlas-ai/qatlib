/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.RandomGraphs.IndepDegree

open Qatlib.Foundations.RandomGraphs
open MeasureTheory

example : binomialGraphEdges (Fin 3) 0 = Measure.dirac ∅ :=
  binomialGraphEdges_zero _

example : incidentDegree (⊤ : SimpleGraph (Fin 2)) ({0} : Finset (Fin 2)) = 1 := by
  decide
