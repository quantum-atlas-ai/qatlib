/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PolynomialPath.Scale
public import Qatlib.Papers.QImagTime19.MainResults.MarginalControl
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Error in the whole reduced state of one selected trajectory
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PolynomialPath

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (retained)
open Qatlib.Papers.QImagTime19.MainResults.ClusterReadout (restrict)

variable {N m n h b L : ℕ} [NeZero m] {B : Finset (Fin m)} {H K : Fin m → Op N}
    {ψ : State (Bits N)} {τ δ β : ℝ}

/-- All updates outside B are skipped, with no sensitivity cost. The
bound for each retained term is proportional to the physical step
size and thus cancels its visit count in n sweeps. -/
theorem marginal_error (hn : 0 < n) (hβ : |β| ≤ 1) (ht : |β/n| ≤ 1/2)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hK : ∀ i, ‖filterOp (H i) (β/n) - K i‖ ≤ |β/n|/2^b)
    (hb : 1 ≤ b) (hψ : ‖ψ‖ = 1) (hL : L ≤ n*m) (hc : B.card ≤ h)
    (S : Finset (Fin N)) :
    traceDist (marginal S (trotterSeq (restrict H B) (β/n) ψ L))
      (marginal S (path (selected K B) ψ L)) ≤ 2^(3+5*h) / 2^b := by
  have hd := small ht hb
  have hu := unit (valid hH ht hK hd B) hψ L
  have hv := compare_path hH ht hK hd (by positivity) hψ B L
  have hh := MarginalControl.region_le S (trotterSeq_norm_eq_one (restrict H B) (β/n) hψ L) hu
  exact hh.trans ((mul_le_mul_of_nonneg_left hv (by norm_num)).trans
    (allowance_bound hn hβ (count_bound hL hc) b))

end Qatlib.Papers.QImagTime19.MainResults.PolynomialPath
