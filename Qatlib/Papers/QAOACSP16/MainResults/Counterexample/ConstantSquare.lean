/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Derivative
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Two boundary cases in the preliminary estimates of Section 6

An ordinary coordinate is nonconstant while its square is constant.
A two-coordinate table may ignore a listed coordinate. The printed
Lemma 9 needs an actual dependence hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.SignError

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-- A nonconstant linear character has constant square. The
strict event in (6.2) has probability zero even for k = 1. -/
theorem equation62_counterexample :
    sgn true ≠ sgn false ∧
      eventMass uniformBool (fun b =>
        Real.sqrt (uniformBool.expect fun t => sgn t ^ 2) < |sgn b|) = 0 ∧
      (0:ℝ) < 1/4 * Real.exp (-4) := by
  have he : uniformBool.expect (fun t => sgn t ^ 2) = 1 := by
    norm_num [uniformBool_expect,sgn]
  have ha (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
  refine ⟨by norm_num [sgn],?_,by positivity⟩
  simp [eventMass,he,ha]

/-- The L¹ comparison (6.3) is automatic in precisely the
constant-square case omitted by the strict application of (6.1). -/
theorem constant_square {X : Type} [Fintype X] [DecidableEq X]
    (L : FinDist X) (f : X → ℝ) (q : ℝ) (hq : ∀ x, f x ^ 2 = q) :
    L.expect (fun x => |f x|) = Real.sqrt (L.expect fun x => f x ^ 2) := by
  have he (x : X) : |f x| = Real.sqrt q := by rw [← hq x,Real.sqrt_sq_eq_abs]
  rw [funext hq,funext he,expect_const,expect_const]

/-- A two-site encoding of one literal with its second site unused. -/
def literal : Predicate Bool where
  scope := Finset.univ
  val x := if x false then 1 else 0
  locality x y h := by rw [h false (Finset.mem_univ _)]

/-- Both the active coordinate and the unused one can have zero
derivative variance on a nonconstant table of declared arity two. -/
theorem lemma9_counterexample :
    literal.scope.card = 2 ∧
    literal.val (fun _ => false) ≠ literal.val (fun _ => true) ∧
    (∀ j, uniformCube.variance (Greedy.slope literal j) = 0) ∧
    (0:ℝ) < 1/2^(2+2:ℕ) := by
  refine ⟨by simp [literal],by simp [literal],?_,by norm_num⟩
  have h (j : Bool) : Greedy.slope literal j = fun _ => if j then (0:ℝ) else 1/2 := by
    funext x
    cases j <;> norm_num [Greedy.slope,literal,Function.update]
  intro j
  rw [h,FinDist.variance,expect_const]
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,expect_const]

end Qatlib.Papers.QAOACSP16.MainResults.SignError
