/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Local
public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Centered
public import Qatlib.Papers.QAOACSP16.MainResults.Performance.MeanGain
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Variance and typical instances for the actual expected score

Both estimates concern the draw of the input predicates. One
version compares the expected score to the ensemble baseline.
The second version compares to each sampled instance's own
baseline, without supposing these baselines coincide.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open PredicateFour.CSPModel PredicateFour.CSPFamily Readout Estimate Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open TypicalQaoa.Concentration

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} (T : Selection F) {k D : ℕ} {v : ℝ}

/-- One clause depends on the random parameters of its incident
clauses, under the exact truncated preparation Hamiltonian. -/
theorem clause_uses (β γ : ℝ) (i : Fin F.m) :
    uses (labels F.scope i) (T.clause β γ i) :=
  local_predicate F.scope T.drive T.inside β γ i (F.pred i) (F.pred_scope i)

/-- Centering by the actual sampled mean adds no dependency. -/
theorem increment_uses (β γ : ℝ) (i : Fin F.m) :
    uses (labels F.scope i) (T.increment β γ i) := by
  intro ω ψ he
  have hi := he i (Dependence.self _ ((T.active i).mono (T.inside i)))
  rw [increment,increment,T.clause_uses β γ i ω ψ he,hi]

variable (hb : F.BooleanValues)
include hb

/-- The difference between a measured probability and the
corresponding uniform-assignment probability lies in [−1,1]. -/
theorem increment_unit (β γ : ℝ) (i : Fin F.m) (ω : Fin F.m → P) :
    |T.increment β γ i ω| ≤ 1 := by
  let Q := F.pred i (ω i)
  have h₁ : T.clause β γ i ω ∈ Set.Icc (0:ℝ) 1 := unit _ _ _ (hb i (ω i))
  have h₂ : constraintMean Q ∈ Set.Icc (0:ℝ) 1 := by
    have hn : 0 < (Fintype.card (V → Bool):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun z _ => (hb i (ω i) z).1) hn.le,
      (div_le_one hn).mpr ?_⟩
    exact (Finset.sum_le_sum (s := Finset.univ) (fun z _ => (hb i (ω i) z).2)).trans_eq
      (by simp)
  change |T.clause β γ i ω - constraintMean Q| ≤ 1
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩

variable (hw : F.BoundedArity k) (hd : F.BoundedDegree (D+1)) (hk : 0 < k)
include hw hd hk

/-- Eq. (4.33) for any real angles, independent of the mean-gain
argument and without a typicality assumption. -/
theorem instance_variance (β γ : ℝ) :
    F.instanceLaw.variance (T.output β γ) ≤
      F.m * ((k:ℝ)*((k:ℝ)-1)*D+k) * ((D:ℝ)+1) := by
  have h := Dependence.variance F.scope (k := k) (D := D) hw hd
    (fun _ => F.law) (T.clause β γ)
    (fun i ω => unit _ _ _ (hb i (ω i))) (T.clause_uses β γ)
  rw [funext (T.output_sum β γ)]
  rwa [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,
    Nat.cast_add,Nat.cast_one] at h

variable (ht : F.Typical) (hD : 0 < D) (hv : 0 < v)
variable (hm : v * F.m ≤ T.mass) (hs : slack k ≤ rate k v * Real.sqrt D)
include ht hD hv hm hs

/-- The ensemble-baseline estimate in (4.34)–(4.35), with the
finite variance constant and all circuit and mean inputs proved. -/
theorem family_tail :
    1 - 4 * ((k:ℝ)*((k:ℝ)-1)*D+k) * ((D:ℝ)+1) * D / (rate k v ^ 2 * F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        F.muFamily * F.m + rate k v * F.m / (2 * Real.sqrt D) ≤
          T.output (angle k) (phaseAngle D) ω) :=
  instance_tail_bound _ _ _ _ _ _ _ F.hm hD (rate_pos k hv)
    (T.expected_score ht hb hw hd hD hm hs) (T.instance_variance hb hw hd hk _ _)

/-- A guarantee relative to each sampled baseline with explicit
failure probability bounded by a constant times D³/m. -/
theorem instance_tail :
    1 - failure k D F.m (rate k v) ≤
      eventMass F.instanceLaw (fun ω => rate k v * F.m / (2 * Real.sqrt D) ≤
        T.advantage (angle k) (phaseAngle D) ω) :=
  centered_tail F.scope (fun _ => F.law) (T.increment _ _) (T.advantage _ _) hw hd
    (T.increment_unit hb _ _) (T.increment_uses _ _) (T.advantage_sum _ _) F.hm hk hD
    (rate_pos k hv) (T.average_gain ht hb hw hd hD hm hs)

end Qatlib.Papers.QAOACSP16.MainResults.Selection
