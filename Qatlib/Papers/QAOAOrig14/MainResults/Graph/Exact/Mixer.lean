/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Finite
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Shape

@[expose] public section

/-!
# Symbolic paired amplitudes for mixer layers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults Definitions Message
variable {p : ℕ}

/-- Both signs of an actual mixer entry are represented with
rational coefficients. -/
theorem mixer_entry (i : Fin p) (u v : Bool) :
    ComplexExpr (fun a : Angles p => q (a.1 i) u v) ∧
    ComplexExpr (fun a : Angles p => q (-a.1 i) u v) := by
  have hc : RealExpr (fun a : Angles p => Real.cos (a.1 i)) :=
    RealExpr.cos false i
  have hs : RealExpr (fun a : Angles p => Real.sin (a.1 i)) :=
    RealExpr.sin false i
  by_cases h : u = v
  · simp only [q,ite_eq_left h,Real.cos_neg]
    exact ⟨ComplexExpr.ofReal hc,ComplexExpr.ofReal hc⟩
  simp only [q,ite_eq_right h,Real.sin_neg]
  exact ⟨ComplexExpr.unit.mul (ComplexExpr.ofReal hs),
    ComplexExpr.unit.mul (ComplexExpr.ofReal hs.neg)⟩

/-- The paired one-qubit weight includes the exact normalization 1/2. -/
theorem mixer_path (z : Bits p) :
    ComplexExpr (fun a : Angles p => f a.1 z) := by
  have hh : ComplexExpr (fun _ : Angles p => (1/2 : ℂ)) := by
    simpa using (ComplexExpr.rat (p := p) (1/2))
  simp only [paired]
  refine hh.mul <| ComplexExpr.prod Finset.univ
    (fun i a => pair a.1 z i) (fun i _ => ?_)
  exact (mixer_entry i _ _).1.mul (mixer_entry i _ _).2

/-- Tensoring all local wires introduces no irrational coefficient. -/
theorem all_wires {V : Type} [Fintype V] (z : V → Bits p) :
    ComplexExpr (fun a : Angles p => ∏ v, f a.1 (z v)) :=
  ComplexExpr.prod Finset.univ _ fun v _ => mixer_path (z v)

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
