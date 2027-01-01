/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterResult.Local
public import Qatlib.Papers.QImagTime19.MainResults.ClusterResult.Primitive
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Execution
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ContinuousBudget
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Joint charge for input computation, local solve, compiler and native gates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterNative

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (rightStar scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (acquire cost)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {N d m n k r q l L : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {p : Fin N ↪ (Fin d → ℤ)}
    {a : Fin N → State Bool} {A : Filters F} {τ β C v ε : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.ClusterProgram
  (Solver Accurate Charge svd svd_charge svd_accurate work controller supported one_step)
open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level global_budget)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (curve sites)
open Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth (slope exponent budget)

variable [NeZero m] {s : Solver N} {h : ℕ}

open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.WindowPulse (bits reach)

variable {w : ℕ}
open Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
  (nativeSteps nativeTotalWork gateBound compile_native_sequence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence (output_eq)

/-- Include the actual compiler and execution after the solve, in the
same scalar and native gate units as the prior Givens construction. -/
def price (q k l n r h : ℕ) := cost q k l n r + scalarCost (2^q) + h + 21 * 64^q

omit [NeZero m] in
theorem compiler (q k r l : ℕ) : (64:ℕ)^q ≤ 2^(slope k r*(q+l)) := by
  have hu : 6 ≤ slope k r := by unfold ClusterGrowth.slope; omega
  have he : (64:ℕ)^q = 2^(6*q) := by rw [pow_mul]; rfl
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hu (Nat.le_add_right _ _))

omit [NeZero m] in
theorem per_step {a₀ c : ℕ} (hc : h ≤ a₀*2^(c*(q+l))) (k r n : ℕ) :
    price q k l n r h ≤ (124 + a₀ + 8*r*n)*2^(max (slope k r) c*(q+l)) := by
  have hs := ClusterGrowth.single q k l n r
  have hp := ClusterGrowth.product q k r l
  have hg := compiler q k r l
  have hm : 2^(slope k r*(q+l)) ≤ (2:ℕ)^(max (slope k r) c*(q+l)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hh : 2^(c*(q+l)) ≤ (2:ℕ)^(max (slope k r) c*(q+l)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _))
  unfold price
  linarith only [hs,hp,hg,hc,Nat.mul_le_mul_left (124 + 8*r*n) hm,Nat.mul_le_mul_left a₀ hh]

theorem envelope (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) (hn : 0 < n)
    (N k r a₀ c h : ℕ) :
    let L := n*m
    let q := sites N k d n m C (ε/2)
    let l := level L ε + 1
    h ≤ a₀*2^(c*(q+l)) →
    (↑(L * price q k l n r h : ℕ) : ℝ) ≤
      (↑(124+a₀+8*r:ℕ):ℝ) * curve (exponent C ε k d (max (slope k r) c)) d L := by
  intro L q l hc
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_left L (per_step hc k r n))).trans
    (ClusterGrowth.envelope hC hε hd hn (Nat.pos_of_neZero m)
      N k (124+a₀) (8*r) (max (slope k r) c))

end Qatlib.Papers.QImagTime19.MainResults.ClusterNative
