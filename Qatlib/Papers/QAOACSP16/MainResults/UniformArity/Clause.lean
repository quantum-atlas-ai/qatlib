/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Holes
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Bias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A balanced literal with one or three exceptional assignments

The predicate accepts the preferred value of the marked variable.
On a translated exceptional row it accepts either value. The
independent sign and translation law makes it typical pointwise.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V] (j : V) (S : Finset V) (a b : V)
variable {h : ℕ}

/-- One signed literal with a translated collection of overrides. -/
def clause (q : Bool × (V → Bool)) : Predicate V where
  scope := insert j S
  val x := if x j = q.1 then 1 else hole S a b q.1 q.2 x
  locality x y hx := by
    rw [hx j (Finset.mem_insert_self _ _),local_hole S a b _ _
      (fun v hv => hx v (Finset.mem_insert_of_mem hv))]

/-- Every table is exactly Boolean valued. -/
theorem boolean (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (q : Bool × (V → Bool)) (x : V → Bool) :
    (clause j S a b q).val x = 0 ∨ (clause j S a b q).val x = 1 := by
  simp only [clause]
  split
  · exact Or.inr rfl
  exact binary S a b ha hb hab _ _ _

/-- Typicality under independent sign and translation, even for each
choice of the complete register. -/
theorem typical (hh : 3 ≤ h) (hs : S.card = h) :
    IsTypical (clause j S a b) (law V hh) := by
  rw [Walsh.typical_iff]
  intro T ht
  rw [← Walsh.average (law V hh) (fun q => (clause j S a b q).val)]
  have he (x : V → Bool) :
      (law V hh).expect (fun q => (clause j S a b q).val x) =
        bias h + (1-bias h)*(3/size h) := by
    rw [law,Avg.nested,expect]
    cases hx : x j <;>
      simp only [clause,hx,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,
        Avg.constant,average_t,hs,count,mul_one]
    · have e := balance hh
      unfold size at *
      linarith only [e]
    · rfl
  rw [funext he,Walsh.constant _ ht]

variable (hj : j ∉ S)
include hj

/-- The derivative is zero exactly on an exceptional row. -/
theorem derivative (q : Bool × (V → Bool)) (x : V → Bool) :
    Greedy.slope (clause j S a b q) j x =
      sgn q.1 / 2 * (1 - hole S a b q.1 q.2 x) := by
  have he (v : Bool) : hole S a b q.1 q.2 (Function.update x j v) =
      hole S a b q.1 q.2 x :=
    local_hole _ _ _ _ _ (fun i hi => Function.update_of_ne
      (show i ≠ j from fun e => hj (e ▸ hi)) _ _)
  simp only [Greedy.slope,clause,Function.update_self,he]
  cases q.1 <;> norm_num <;> ring

/-- The threshold averages over frozen bits of the realized table. -/
theorem mean (hs : S.card = h) (q : Bool × (V → Bool)) :
    MeanRule.center (clause j S a b q) j =
      sgn q.1 / 2 * (1-count q.1/size h) := by
  rw [MeanRule.center,← Partition.normalized,funext (derivative j S a b hj q),
    Avg.mul,Avg.sub,Avg.constant,average_x,hs,size]

end Qatlib.Papers.QAOACSP16.MainResults.Holes
