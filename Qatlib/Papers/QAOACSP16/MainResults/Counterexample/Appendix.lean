/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Counterexample.Maximal
public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.DegreeAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of (A.6) for one allowed adaptive tie rule

The draw selects a nonzero highest-degree term. The selected
support is always proper and no two clauses collide. Nonetheless
the cosine expectation stays above a positive constant as D grows.
This example addresses only choices influenced by the sampled table.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Adaptive

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Walsh Estimate

variable {m D : ℕ} (hm : 0 < m)

/-- The coefficient selected after the sample is observed. -/
def selected (D : ℕ) (i : Fin m) (ω : Fin m → Bool) :=
  coeff ((family D hm).pred i (ω i)).val (chosen D i (ω i))

/-- The sum of all coefficients at the marked support as in (A.5). -/
def merged (D : ℕ) (i : Fin m) (ω : Fin m → Bool) :=
  ∑ j : Fin m, if chosen D j (ω j) = chosen D i (ω i) then selected hm D j ω else 0

/-- The left side of (A.6), with the actual selected and merged weights. -/
def cosine (D : ℕ) (i : Fin m) :=
  (family D hm).instanceLaw.expect fun ω =>
    selected hm D i ω * Real.cos (2*phaseAngle D*merged hm D i ω)

/-- The selected coefficient is constant and no merging takes place. -/
theorem coefficients (D : ℕ) (i : Fin m) (ω : Fin m → Bool) :
    selected hm D i ω = 1/4 ∧ merged hm D i ω = 1/4 := by
  have hs : selected hm D i ω = 1/4 := (maximal hm D i (ω i)).2.2.2.2.1
  refine ⟨hs,?_⟩
  have he (j : Fin m) : chosen D j (ω j) = chosen D i (ω i) ↔ j = i :=
    (distinct D ω).eq_iff
  simp only [merged,he,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hs]

/-- The adaptive choice makes the expectation order one. -/
theorem constant_lower (hd : 0 < D) (i : Fin m) :
    7/32 ≤ cosine hm D i := by
  have hs : cosine hm D i = (1:ℝ)/4 * Real.cos (phaseAngle D/2) := by
    let L : FinDist (Fin m → Bool) := (family D hm).instanceLaw
    refine Eq.trans (congrArg L.expect ?_) (expect_const L _)
    funext ω
    change selected hm D i ω * Real.cos (2*phaseAngle D*merged hm D i ω) = _
    rw [(coefficients hm D i ω).1,(coefficients hm D i ω).2,
      show 2*phaseAngle D*(1/4) = phaseAngle D/2 by ring]
  rw [hs]
  have h := phase_scale hd
  have he : 1 - (phaseAngle D / 2)^2 / 2 ≤ Real.cos (phaseAngle D / 2) :=
    Real.one_sub_sq_div_two_le_cos
  nlinarith [h.1,h.2.1]

/-- No uniform O(1/D) bound in (A.6) applies to all arbitrary
maximal choices. D is attained, with D³/m as small as requested. -/
theorem equationA6_counterexample (C : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (D m : ℕ) (hm : 0 < m), N ≤ D ∧ 0 < D ∧ (D:ℝ)^3 / m < ε ∧
      (family D hm).Typical ∧ Function.Injective (family D hm).scope ∧
      (family D hm).BoundedDegree D ∧
      (Finset.univ.filter fun i => Sum.inl none ∈ (family D hm).scope i).card = D ∧
      ∀ i, C / D < cosine hm D i := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (32*C) (1/ε))
  let D := n + N + 1
  have hD : 0 < D := Nat.succ_pos _
  have he : max (32*C) (1/ε) < (D:ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (by unfold D;omega))
  have hd : D ≤ D^4 := Nat.le_self_pow (by decide) _
  have hm : 0 < D^4 := hD.trans_le hd
  refine ⟨D,D^4,hm,by unfold D;omega,hD,?_,law hm D,scopes _ _,degree hm hD hd,
    attained hm hd,fun i => ?_⟩
  · have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt he)
    rw [Nat.cast_pow,show (D:ℝ)^3 / (D:ℝ)^4 = 1/D by field_simp,div_lt_iff₀ (by positivity)]
    exact h.trans_eq (mul_comm _ _)
  · apply lt_of_lt_of_le _ (constant_lower hm hD i)
    rw [div_lt_iff₀ (by positivity)]
    linarith [(le_max_left _ _).trans_lt he,Nat.cast_nonneg (α := ℝ) D]

end Qatlib.Papers.QAOACSP16.MainResults.Adaptive
