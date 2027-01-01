/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary.ExactOdd
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Exact

@[expose] public section

/-!
# Corrected formula throughout the size range in Section IV

The original hypothesis 2p < N leaves just one additional size
beyond the noncolliding regime. There the classical ceiling is
attained and the extrapolated value is strictly too large.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Optimization

variable {p : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hp : 0 < p) (hn : 2*p < Fintype.card V)
include hd hc hp hn

/-- Exact replacement on the paper's full range p < N/2. -/
theorem corrected_formula :
    maximum (Graph.instanceOf G) p =
      if Fintype.card V = 2*p+1 then (Fintype.card V:ℝ)-1
      else Fintype.card V * (2*(p:ℝ)+1) / (2*p+2) := by
  split
  · exact Boundary.maximum_boundary hd hc (by assumption)
  · exact maximum_exact hd hc hp (by omega)

/-- Within that range the original expression is correct exactly
when the two sides of the cone have distinct endpoints. -/
theorem formula_iff :
    maximum (Graph.instanceOf G) p = Fintype.card V * (2*(p:ℝ)+1) / (2*p+2) ↔
      2*p+2 ≤ Fintype.card V := by
  refine ⟨fun he => ?_,maximum_exact hd hc hp⟩
  by_contra h
  exact (odd_boundary hd hc p (by omega)).2.2.ne he

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
