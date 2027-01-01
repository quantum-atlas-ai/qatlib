/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.OneRow
public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Operator

@[expose] public section

/-!
# Exact recovery of the rounded matrix from the query-implemented list
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotTerms

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots (Class)
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
  (weight axis axis_norm signed approximate)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {D d n m b a : ℕ} {I J Ω : Type}
  (v : Fin D ≃ Reg n) (M : J → ℝ) (l : ℕ) (T : Ω → J → Input D d) (j : J)

/-- Opposite phases cancel all padding, unused swaps and reverse
directions before the bit planes are reassembled. -/
theorem bit_plane (ω : Ω) (s : Bool) (i : Fin (l+1)) :
    (∑ k : Class d n, ∑ side : Bool,
      coefficient M l j (s,i,k,side) • gate v M l T j ω (s,i,k,side)) =
    (axis s * weight (M j) l i) • (SlotDevice.plane (format M l) T j s i ω).matrix := by
  let p := SlotDevice.plane (format M l) T j s i ω
  have hz (a b : Fin D) (he : (T ω j).matrix a b = 0) : p.enabled a b = false := by
    change DyadicValue.bits (M j) l ((T ω j).matrix a b) s (some i) = false
    rw [he,DyadicValue.absent]
  rw [←p.recover v (T ω j).slots hz]
  simp only [Finset.smul_sum,smul_smul]
  rfl

theorem combine (ω : Ω) :
    (row v M l T j ω).op = ∑ s : Bool, ∑ i : Fin (l+1),
      (axis s * weight (M j) l i) • (SlotDevice.plane (format M l) T j s i ω).matrix := by
  let f := fun x : Index d n l => coefficient M l j x • gate v M l T j ω x
  change (∑ i, f (label d n l i)) = _
  rw [Equiv.sum_comp (label d n l) f,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact bit_plane v M l T j ω s i

/-- Signed component expansion preserves the exact rounded entries. -/
theorem recover (ω : Ω) (hp : 0 < M j) (hb : ‖(T ω j).matrix‖ ≤ M j) :
    (row v M l T j ω).op = DyadicValue.matrix (M j) l (T ω j).matrix := by
  rw [combine]
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact DyadicValue.sum_components hp
    ((SparseLists.entry (T ω j).matrix a b).trans hb) l

theorem error (ω : Ω) (hp : 0 < M j) (hb : ‖(T ω j).matrix‖ ≤ M j) :
    ‖(row v M l T j ω).op - (T ω j).matrix‖ ≤ ((D:ℝ)^2*(2/2^l))*M j := by
  rw [recover v M l T j ω hp hb]
  exact DyadicValue.operator_error hp l _

end Qatlib.Papers.LindbladSim16.MainResults.SlotTerms
