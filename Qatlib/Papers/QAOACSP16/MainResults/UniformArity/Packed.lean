/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Factor
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Shift
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An upper bound at a marked variable on every fixed mask

The generic gain is the actual term in the simultaneous assignment.
The only special hypothesis at this step specifies the tables of
its active group. Other labels do not have to be active or disjoint.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open PredicateFour.CSPModel PredicateFour.CSPFamily Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V] {h : ℕ}

/-- An actual signed table with h auxiliary bits at the designated site. -/
def Marked (h : ℕ) (j : V) (f : Bool × (V → Bool) → Predicate V) :=
  ∃ (S : Finset V) (a b : V), S.card = h ∧ j ∉ S ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
    f = clause j S a b

/-- A centered derivative has an integral jump and a biased shift. -/
theorem unpack (j : V) (x : V → Bool) (f : Bool × (V → Bool) → Predicate V)
    (hf : Marked h j f) : ∃ J : Bool × (V → Bool) → ℤ, ∀ q,
      |Greedy.slope (f q) j x| ≤ 1/2 ∧ (Greedy.slope (f q) j x = 0 ∨ J q = 0) ∧
      2*MeanRule.deviation (f q) j x = (J q:ℝ) + shift q.1/size h := by
  obtain ⟨S,a,b,hs,hj,ha,hb,hab,rfl⟩ := hf
  exact ⟨fun q => jump S a b q x,fun q =>
    ⟨MeanRule.half _ _ (boolean j S a b ha hb hab q) x,separated S a b j hj q x,
      shift_eq S a b j ha hb hab hj hs q x⟩⟩

/-- Two-sided exponential envelope depending only on the active count. -/
def envelope (hh : 3 ≤ h) (n : ℕ) :=
  (plus hh)^n + Real.exp (-size h/64)*(minus hh)^n

/-- The actual printed response at a site with a specified list of active
override tables. No randomness in the frozen assignment is needed yet. -/
theorem response_bound (hh : 3 ≤ h) (F : CSPFamily V (Bool × (V → Bool))) (j : V)
    (r x b : V → Bool) (ht : F.Typical) (hl : F.law = law V hh)
    (hm : ∀ i ∈ active F.scope r j, Marked h j (F.pred i))
    {d : ℝ} (hd : ((active F.scope r j).card:ℝ) ≤ d) :
    MeanRule.response F j r x b ≤ d * envelope hh (active F.scope r j).card := by
  let S := active F.scope r j
  let u := gradient F j x
  let z := MeanRule.centered F j x
  have he (i : Fin F.m) : ∃ J : Bool × (V → Bool) → ℤ, i ∈ S → ∀ q,
      |u i q| ≤ 1/2 ∧ (u i q = 0 ∨ J q = 0) ∧
      2*z i q = (J q:ℝ) + shift q.1/size h := by
    by_cases hi : i ∈ S
    · obtain ⟨J,hJ⟩ := unpack j x (F.pred i) (hm i hi)
      exact ⟨J,fun _ => hJ⟩
    exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose J hJ using he
  have hn : 0 < size h := by unfold size;positivity
  rw [MeanRule.score_eq]
  have hb := IntegralJump.compare (fun _ : Fin F.m => F.law) u z drift J S hn hd
    (MeanRule.gradient_zero F j x ht) (fun i hi t => (hJ i hi t).1)
    (fun i hi t => (hJ i hi t).2.1) (fun i hi t => (hJ i hi t).2.2) (b j)
  refine hb.trans_eq ?_
  rw [hl,factor_plus,factor_minus]
  rfl

end Qatlib.Papers.QAOACSP16.MainResults.Holes
