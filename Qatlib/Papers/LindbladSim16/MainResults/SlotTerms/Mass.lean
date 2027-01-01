/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.OneRow

@[expose] public section

/-!
# Coefficient mass bounded independently of answer precision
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

theorem coefficient_norm (hp : 0 < M j) (x : Index d n l) :
    ‖coefficient M l j x‖ = weight (M j) l x.2.1 / 2 := by
  have hw : 0 ≤ weight (M j) l x.2.1 :=
    mul_nonneg (DyadicValue.positive hp l).le (by positivity)
  rw [coefficient,norm_mul,norm_mul,axis_norm,Complex.norm_of_nonneg hw]
  simp [div_eq_mul_inv]

private theorem class_mass (hp : 0 < M j) (s : Bool) (i : Fin (l+1)) (k : Class d n) :
    (∑ b : Bool, ‖coefficient M l j (s,i,k,b)‖) = weight (M j) l i := by
  rw [Fintype.sum_bool,coefficient_norm M l j hp,coefficient_norm M l j hp]
  dsimp only
  ring

theorem mass (ω : Ω) (hp : 0 < M j) :
    coefficientMass (row v M l T j ω).coeff =
      2*Fintype.card (Class d n)*(∑ i : Fin (l+1), weight (M j) l i) := by
  let f := fun x : Index d n l => ‖coefficient M l j x‖
  change (∑ i, f (label d n l i)) = _
  rw [Equiv.sum_comp (label d n l) f,Fintype.sum_prod_type]
  have hs (s : Bool) :
      (∑ x, f (s,x)) = Fintype.card (Class d n)*(∑ i : Fin (l+1), weight (M j) l i) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [f,class_mass M l j hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.sum_bool,hs,hs]
  ring

/-- The polynomial factor multiplying the known bound per row. -/
def overhead (d n : ℕ) : ℝ := 4*d^2*(2*n+1)

theorem overhead_nonneg (d n : ℕ) : 0 ≤ overhead d n := by
  unfold overhead
  positivity

theorem mass_le (ω : Ω) (hp : 0 < M j) :
    coefficientMass (row v M l T j ω).coeff ≤ overhead d n * M j := by
  rw [mass v M l T j ω hp]
  refine (mul_le_mul_of_nonneg_left (DyadicValue.weights hp l)
    (show 0 ≤ 2*(Fintype.card (Class d n):ℝ) by positivity)).trans_eq ?_
  rw [LocalSlots.class_card,overhead]
  push_cast
  ring

end Qatlib.Papers.LindbladSim16.MainResults.SlotTerms
