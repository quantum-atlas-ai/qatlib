/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.ConditionalBornCounts
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability

/-!
# Exact conditional interval weights of quantum queries

[BlancDocterStrassleTan2026], Claim 10.5 and Proposition 10.6. Each original oracle query
is inspected immediately before that instruction. Its address lies in the requested dyadic
interval exactly when the supplied bit string prefixes its address register. Queries at
already fixed addresses do not contribute to the remaining-coordinate weight.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
open Finset
open Qatlib.Papers.Influence26.OracleCompletion.PathTranscript
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
variable {m l : ℕ}

/-- The sparse instruction actually invokes the Boolean oracle. -/
def isQuery : PathGate m l → Bool
  | .oracle _ _ => true
  | _ => false

/-- All oracle call positions of the finite circuit description, each charged once. -/
def queryPositions (gs : List (PathGate m l)) : Finset (Fin gs.length) :=
  univ.filter fun j => isQuery (gs.get j)=true

/-- A bit-prefix test on the address register, omitting the addresses already known to
the simulator. This reads only the port wires and the fixed transcript. -/
def intervalTest (port : Port m l) (fixed : List (Reg l×Bool)) (addressPrefix : List Bool)
    (r : Reg m) : Bool :=
  let a : Reg l := fun j => r (port.address j)
  (fixed.lookup a).isNone && addressPrefix.isPrefixOf (List.ofFn a)

/-- The sum of the actual, pre-query Born masses of the requested address interval,
on one fixed completion. -/
noncomputable def intervalWeight (port : Port m l) (gs : List (PathGate m l)) (r : Reg m)
    (fixed : List (Reg l×Bool)) (addressPrefix : List Bool) (X : Reg l→Bool) : ℝ :=
  ∑ j ∈ queryPositions gs, MeasureProb (Run (oracleMatrix port (fill fixed X))
    ((gs.take j.val).map instruction) (Ket r))
    (univ.filter fun y => intervalTest port fixed addressPrefix y=true)

/-- Compute the rational expected query weight with one signed-predicate count per call
position. Every witness and input to an individual count has length polynomial in the
explicit circuit, port and restriction; the formula never materializes an oracle table. -/
def intervalEstimator (port : Port m l) (gs : List (PathGate m l)) (r : Reg m)
    (fixed : List (Reg l×Bool)) (addressPrefix : List Bool) : ℚ :=
  ∑ j ∈ queryPositions gs,
    let sub := gs.take j.val
    (conditionalNumerator sub r (intervalTest port fixed addressPrefix) fixed:ℚ) /
      2^(2*sub.length+hcount sub)

/-- The rational interval estimate equals the true total pre-query Born mass averaged over
the common uniform completion. The real oracle appears only in this semantic specification. -/
theorem intervalEstimator_exact (port : Port m l) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (r : Reg m) (fixed : List (Reg l×Bool)) (addressPrefix : List Bool) :
    (intervalEstimator port gs r fixed addressPrefix:ℝ) =
      (∑ X : Reg l→Bool, intervalWeight port gs r fixed addressPrefix X)/(Fintype.card (Reg l→Bool):ℝ) := by
  classical
  unfold intervalEstimator intervalWeight
  push_cast
  rw [Finset.sum_comm (s:=univ) (t:=queryPositions gs),Finset.sum_div]
  apply sum_congr rfl
  intro j _
  have hsub (g) (h : g∈gs.take j.val) : Legal port g := hg g (List.mem_of_mem_take h)
  exact (conditional_born_predicate port (gs.take j.val) hsub r (intervalTest port fixed addressPrefix) fixed).symm

/-- A proper prefix of a complete address splits into the two one-bit extensions. -/
private theorem bitPrefix_split (p x : List Bool) (hx : p.length<x.length) :
    p.isPrefixOf x=true ↔ (p++[false]).isPrefixOf x=true ∨ (p++[true]).isPrefixOf x=true := by
  induction p generalizing x with
  | nil =>
    cases x with
    | nil => simp at hx
    | cons b x => cases b <;> simp [List.isPrefixOf]
  | cons b p ih =>
    cases x with
    | nil => simp at hx
    | cons c x =>
      have hr : p.length<x.length := by simpa using hx
      cases b <;> cases c <;> simp [List.isPrefixOf,ih x hr]

/-- The two one-bit extensions cannot hold on the same complete address. -/
private theorem bitPrefix_disjoint (p x : List Bool) :
    ¬((p++[false]).isPrefixOf x=true ∧ (p++[true]).isPrefixOf x=true) := by
  induction p generalizing x with
  | nil => cases x with
    | nil => simp
    | cons b x => cases b <;> simp [List.isPrefixOf]
  | cons b p ih =>
    cases x with
    | nil => simp
    | cons c x =>
      have hn := ih x
      cases b <;> cases c <;> simp [List.isPrefixOf] at * <;> exact hn

/-- One query's interval projection is the disjoint union of its two child projections. -/
private theorem born_split (port : Port m l) (fixed : List (Reg l×Bool)) (addressPrefix : List Bool)
    (hp : addressPrefix.length<l) (ψ : QState (Reg m)) :
    MeasureProb ψ (univ.filter fun y => intervalTest port fixed addressPrefix y=true)=
      MeasureProb ψ (univ.filter fun y => intervalTest port fixed (addressPrefix++[false]) y=true)+
      MeasureProb ψ (univ.filter fun y => intervalTest port fixed (addressPrefix++[true]) y=true) := by
  classical
  let ev (p : List Bool) := univ.filter fun y => intervalTest port fixed p y=true
  have joint : ev addressPrefix=ev (addressPrefix++[false])∪ev (addressPrefix++[true]) := by
    ext y
    let a : Reg l := fun j => y (port.address j)
    have hs := bitPrefix_split addressPrefix (List.ofFn a) (by simpa using hp)
    simp only [ev,mem_union,mem_filter,mem_univ,true_and,intervalTest,Bool.and_eq_true_iff]
    change _ ∧ addressPrefix.isPrefixOf (List.ofFn a)=true ↔ _
    rw [hs]
    tauto
  have disjoint : Disjoint (ev (addressPrefix++[false])) (ev (addressPrefix++[true])) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact bitPrefix_disjoint addressPrefix _ ⟨(Bool.and_eq_true_iff.mp (mem_filter.mp hy).2).2,
      (Bool.and_eq_true_iff.mp (mem_filter.mp hz).2).2⟩
  change MeasureProb ψ (ev addressPrefix) = MeasureProb ψ (ev (addressPrefix++[false]))+MeasureProb ψ (ev (addressPrefix++[true]))
  rw [joint,measureProb_union ψ disjoint]

/-- The exact conditional query interval mass splits additively down the binary address tree. -/
theorem intervalEstimator_split (port : Port m l) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (r : Reg m) (fixed : List (Reg l×Bool)) (addressPrefix : List Bool)
    (hp : addressPrefix.length<l) :
    intervalEstimator port gs r fixed addressPrefix =
      intervalEstimator port gs r fixed (addressPrefix++[false])+intervalEstimator port gs r fixed (addressPrefix++[true]) := by
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  rw [intervalEstimator_exact port gs hg,intervalEstimator_exact port gs hg,intervalEstimator_exact port gs hg]
  have he (X : Reg l→Bool) : intervalWeight port gs r fixed addressPrefix X =
      intervalWeight port gs r fixed (addressPrefix++[false]) X+
      intervalWeight port gs r fixed (addressPrefix++[true]) X := by
    unfold intervalWeight
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => born_split port fixed addressPrefix hp _
  simp only [he,sum_add_distrib,add_div]

/-- The total expected mass of any address interval is nonnegative and at most the explicit
gate count, independent of the number of possible oracle cells. -/
theorem intervalEstimator_range (port : Port m l) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (r : Reg m) (fixed : List (Reg l×Bool)) (addressPrefix : List Bool) :
    (intervalEstimator port gs r fixed addressPrefix:ℝ) ∈ Set.Icc 0 (gs.length:ℝ) := by
  classical
  rw [intervalEstimator_exact port gs hg]
  have hp : 0 < (Fintype.card (Reg l→Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · exact div_nonneg (sum_nonneg fun X _ => sum_nonneg fun j _ => measureProb_nonneg _ _) hp.le
  · rw [div_le_iff₀ hp]
    calc
      _ ≤ ∑ _X : Reg l→Bool, (gs.length:ℝ) := by
        apply sum_le_sum
        intro X _
        apply le_trans (b:=∑ _j ∈ queryPositions gs, (1:ℝ))
        · exact sum_le_sum fun j _ => by
            have ok := compiled_unitary port (fill fixed X) (gs.take j.val)
              (fun g h => hg g (List.mem_of_mem_take h))
            exact measureProb_le_one (ok.1.normalized_run ok.2 (normalized_ket r)) _
        · have sz := Finset.card_le_univ (queryPositions gs)
          simpa using (show ((queryPositions gs).card:ℝ) ≤ ((Fintype.card (Fin gs.length)):ℝ) by
            exact_mod_cast sz)
      _ = _ := by simp [nsmul_eq_mul,mul_comm]

end Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
