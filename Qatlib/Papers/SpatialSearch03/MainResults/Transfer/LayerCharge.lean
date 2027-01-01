/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Charging every local layer in the optional coherent algorithm

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open scoped InnerProductSpace

/-- Count the instructions requiring a reflection about the seed. -/
def seedCalls (L : List (Fin 6)) := (L.filter (fun k => decide (k = 4))).length

/-- A seed reflection is reversed by another seed reflection.
Inverting the whole list thus preserves their number. -/
theorem seedCalls_backward (L : List (Fin 6)) : seedCalls (backward L) = seedCalls L := by
  have hk (k : Fin 6) : decide (opposite k = 4) = decide (k = 4) := by
    fin_cases k <;> rfl
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [backward,seedCalls,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,List.filter_append,List.length_append] at *
    rw [ih]
    simp only [List.filter_cons,hk,List.filter_nil]
    split <;> simp [add_comm]

/-- Count interaction time, one unit for each instruction and an
additional 2d(n−1) layers whenever instruction four is expanded.
As in the coherent model, exact single-bit rotations are primitives. -/
def layerCharge (n d : ℕ) (t : ℝ) (L : List (Fin 6)) :=
  (ExactAmplification.calls L:ℝ)*t + L.length + (seedCalls L:ℝ)*(2*d*(n-1:ℕ):ℝ)

/-- The full coherent cost, now including the expanded local
reflections, agrees in the two directions. -/
theorem layerCharge_backward (n d : ℕ) (t : ℝ) (L : List (Fin 6)) :
    layerCharge n d t (backward L) = layerCharge n d t L := by
  rw [layerCharge,layerCharge,(backward_cost L).1,(backward_cost L).2,seedCalls_backward]

/-- Extra local work is bounded by six times the dimension, side
length and number of calls multiplied together. -/
theorem layer_extra (n d : ℕ) (L : List (Fin 6))
    (h : L.length ≤ 3*ExactAmplification.calls L) :
    (seedCalls L:ℝ)*(2*d*(n-1:ℕ):ℝ) ≤
      6*(d:ℝ)*n*ExactAmplification.calls L := by
  have h1 : seedCalls L ≤ 3*ExactAmplification.calls L :=
    (List.length_filter_le _ _).trans h
  have h2 : (seedCalls L:ℝ) ≤ 3*ExactAmplification.calls L := by exact_mod_cast h1
  have h3 : ((n-1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 1)
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ 2*(d:ℝ))) (by positivity) (by positivity)).trans_eq ?_
  ring

/-- A depth bound for the actual high-dimensional program, with the
cost of the reflection about the uniform state made explicit. -/
theorem layer_upper {K C g γ t : ℝ} (hd : 2 ≤ d) (hk : 0 < K) (hg : 1 ≤ g)
    (hp : 0 < success γ (0 : V n d) t)
    (hc : (ExactAmplification.calls (walkDesign n d γ t).2:ℝ) ≤ K*Real.sqrt g)
    (ht : coherentCost n d γ t ≤ C*Real.sqrt ((n:ℝ)^d)*g) :
    layerCharge n d t (walkDesign n d γ t).2 ≤ (C+6*d*K)*Real.sqrt ((n:ℝ)^d)*g := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hv : (n:ℝ) ≤ Real.sqrt ((n:ℝ)^d) :=
    Real.le_sqrt_of_sq_le (pow_le_pow_right₀ hn hd)
  have hsq : Real.sqrt g ≤ g := by
    apply le_of_sq_le_sq _ (zero_le_one.trans hg)
    rw [Real.sq_sqrt (zero_le_one.trans hg)]
    exact le_self_pow₀ hg (by decide : 2 ≠ (0:ℕ))
  let L := (walkDesign n d γ t).2
  have hl : L.length ≤ 3 * ExactAmplification.calls L :=
    (design_resources hp (success_le_one _ _ _)).2.2.1
  have h1 : (n:ℝ)*ExactAmplification.calls L ≤ Real.sqrt ((n:ℝ)^d)*(K*g) :=
    mul_le_mul hv (hc.trans (mul_le_mul_of_nonneg_left hsq hk.le)) (by positivity)
      (Real.sqrt_nonneg _)
  change coherentCost n d γ t + (seedCalls L:ℝ)*(2*d*(n-1:ℕ):ℝ) ≤ _
  linarith [layer_extra n d L hl,mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ 6*(d:ℝ))]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
