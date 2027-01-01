/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Transfer
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Upper bound for the optimized path value at all positive depths

The signed ring of length 2p+2 always loses at least one clause.
At every individual edge its mean equals the same open-path value.
This gives one direction of the formula in Section IV for the
noncolliding regime, without any assumption about optimal angles.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph Optimization

variable {p : ℕ}

/-- The normalized path value at all angles is bounded by the
fraction of clauses satisfiable on a ring with one reversed edge. -/
theorem path_upper (hp : 0 < p) (β γ : Fin p → ℝ) :
    pathValue β γ ≤ (2*(p:ℝ)+1)/(2*p+2) := by
  obtain _|k := p
  · omega
  have hn : Even (2*k+1+3) := ⟨k+2,by omega⟩
  have hu := Signed.observe_upper hn β γ
  dsimp only at hu
  rw [Signed.signed_mean (by omega : 2*(k+1)+2 ≤ 2*k+1+3)] at hu
  rw [le_div_iff₀ (by positivity)]
  push_cast at hu ⊢
  linarith only [hu]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hp : 0 < p) (hn : 2*p+2 ≤ Fintype.card V)
include hd hc hp hn

/-- Upper half of the claimed closed form for the true compact-box
maximum, valid at all depths with N ≥ 2p+2. -/
theorem maximum_upper :
    maximum (Graph.instanceOf G) p ≤
      Fintype.card V * (2*(p:ℝ)+1) / (2*p+2) := by
  obtain ⟨a,_,ha⟩ := (maximum_attained (Graph.instanceOf G) p).1
  rw [← ha,objective,mean_path hd hc hn,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (path_upper hp a.1 a.2) (Nat.cast_nonneg _)

/-- It suffices to supply a single feasible angle vector attaining
the bound on the common path. -/
theorem maximum_of_path {a : Angles p} (ha : a ∈ box p)
    (he : pathValue a.1 a.2 = (2*(p:ℝ)+1)/(2*p+2)) :
    maximum (Graph.instanceOf G) p =
      Fintype.card V * (2*(p:ℝ)+1) / (2*p+2) := by
  refine le_antisymm (maximum_upper hd hc hp hn) ?_
  have hl := le_maximum (Graph.instanceOf G) ha
  rw [objective,mean_path hd hc hn,he,← mul_div_assoc] at hl
  exact hl

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
