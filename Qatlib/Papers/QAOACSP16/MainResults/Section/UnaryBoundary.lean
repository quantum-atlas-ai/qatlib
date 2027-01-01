/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.Ties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A conditional obstruction to (6.19) for the printed mean threshold

Definition 1 gives an arity upper bound. If unary scopes are allowed
and the fallback is independent of the input signs, the claimed gain
fails. This family is outside the arity range in the cited algorithm.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Unary

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m D : ℕ} (hm : 0 < m)

/-- Every fixed tie vector has the same upper bound. -/
theorem upper (hd : D ≤ m) (b : Site m → Bool) :
    Centered.average (family D hm) b ≤ (D:ℝ)/2 := by
  rw [Centered.average_eq]
  refine le_trans ?_ (Greedy.Avg.constant (uniformCube (V := Site m)) _).le
  refine Greedy.Avg.mono _ fun r => le_trans ?_ (Greedy.Avg.constant (uniformCube (V := Site m)) _).le
  exact Greedy.Avg.mono _ fun x => fixed hm r x b hd

/-- Averaging over an independent, possibly correlated tie vector
does not improve the upper bound. -/
theorem randomized (hd : D ≤ m) (L : FinDist (Site m → Bool)) :
    L.expect (Centered.average (family D hm)) ≤ (D:ℝ)/2 :=
  (Greedy.Avg.mono L (upper hm hd)).trans_eq (Greedy.Avg.constant L _)

/-- The direct comparison algorithm beats the same input baseline. -/
theorem alternate (hD : 0 < D) (hd : D ≤ m) :
    let F := family D hm
    F.muFamily + 1/(64*8^2*Real.sqrt D) ≤
      F.instanceLaw.expect (fun ω => uniformCube.expect fun r =>
        uniformCube.expect fun x => satFraction (F.instance ω) (Greedy.output F r x ω)) :=
  Greedy.full_scope (typical hm D) (arity hm D) (boolean hm D) (nonempty D)
    (degree hm hD hd) hD (top hm D)

/-- At any prescribed scale, arbitrarily large actual degree and
arbitrarily small D³/m are compatible with failure of (6.19).
The quantified tie laws include a fixed bit vector and uniform
independent tie breaking. Input-dependent choices lie outside the bound. -/
theorem equation619_counterexample {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (N : ℕ) :
    ∃ (D m : ℕ) (hm : 0 < m), N ≤ D ∧ 0 < D ∧ D ≤ m ∧ (D:ℝ)^3/m < ε ∧
      (family D hm).Typical ∧ Function.Injective (family D hm).scope ∧
      (family D hm).BoundedArity 2 ∧ (family D hm).BoundedDegree D ∧
      (Dependence.atVertex (family D hm).scope none).card = D ∧
      (∀ i p, Walsh.coeff ((family D hm).pred i p).val ((family D hm).scope i) ≠ 0) ∧
      (∀ b, Centered.average (family D hm) b < c*m/Real.sqrt D) ∧
      ∀ L : FinDist (Site m → Bool),
        L.expect (Centered.average (family D hm)) < c*m/Real.sqrt D := by
  let D := N+1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨m,hh⟩ := exists_nat_gt (max (D:ℝ) (max ((D:ℝ)^3/ε) ((D:ℝ)/2 * Real.sqrt D/c)))
  have hdm : D < m := Nat.cast_lt.mp ((le_max_left _ _).trans_lt hh)
  have hm := hD.trans hdm
  have hr := (le_max_right _ _).trans_lt hh
  have hs : (D:ℝ)^3/m < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm ε]
    exact (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hr)
  have hg : (D:ℝ)/2 < c*m/Real.sqrt D := by
    rw [lt_div_iff₀ (by positivity),mul_comm c]
    exact (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hr)
  exact ⟨D,m,hm,Nat.le_succ _,hD,hdm.le,hs,typical hm D,distinct D m,arity hm D,
    degree hm hD hdm.le,center hm hdm.le,top hm D,fun b => (upper hm hdm.le b).trans_lt hg,
    fun L => (randomized hm hdm.le L).trans_lt hg⟩

end Qatlib.Papers.QAOACSP16.MainResults.Unary
