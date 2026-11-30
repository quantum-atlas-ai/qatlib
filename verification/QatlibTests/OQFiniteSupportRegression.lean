/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Program
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.InputHybrid
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.BudgetTruncation
public import Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.MarkedColumns

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Qatlib.Foundations.PureStateMath Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator
namespace QatlibTests.FiniteSupportRegression

/-- Joint total variation equals the prior-weighted variation of the conditional laws. -/
theorem consume_joint_variation_identity {H T : Type} [Fintype H] [Fintype T]
    (μ : FinDist H) (P Q : H → FinDist T) :
    (∑ ht : H × T, |(jointLaw μ P).prob ht-(jointLaw μ Q).prob ht|)/2=
      ∑ h, μ.prob h*((∑ t, |(P h).prob t-(Q h).prob t|)/2) := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.joint_variation_identity μ P Q

/-- Truncating a program preserves the weighted sum after coarsening its output paths. -/
theorem consume_truncate_weight_sum {D R : ℕ} (O : Bool → QuantumChannel D D) (S : ℝ → Fin R)
    (P : Program D R) (q s : ℕ) (ρ : Operator D) (f : Option (Path P) → ℝ) :
    (∑ p,(Matrix.trace (pathMap O S (truncateProgram P q s) p ρ)).re*f (finishPath P q s p))=
    ∑ p,(Matrix.trace (pathMap O S P p ρ)).re*f (budgetOutcome P q s p) := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.truncate_weight_sum O S P q s ρ f

/-- A cost truncation retains at least five eighths of the good-event probability. -/
theorem consume_retained_good_mass {X : Type} [Fintype X] [DecidableEq X]
    (μ : FinDist X) (cost : X → ℕ) (G : Finset X) (B : ℝ) (K : ℕ)
    (hG : 2/3 ≤ ∑ p∈G,μ.prob p) (hcost : μ.expect (fun p => (cost p : ℝ)) ≤ B)
    (hK : 24*B ≤ (K : ℝ)) :
    5/8 ≤ ∑ p∈G.filter (fun p => cost p ≤ K),μ.prob p := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.retained_good_mass μ cost G B K hG hcost hK

/-- A local oracle bound controls the total variation of an adaptive query transcript. -/
theorem consume_adaptive_query_hybrid {H : Type} [Fintype H] {D R : ℕ}
    (μ : FinDist H) (O : H → Bool → QuantumChannel D D) (O0 : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (δ : ℝ) (hδ : 0≤δ)
    (hlocal : ∀ mode (ρ : Operator D),ρ.PosSemidef →
      (∑ h,μ.prob h*(Matrix.traceNorm ((O h mode).map ρ-(O0 mode).map ρ)/2))≤δ*(Matrix.trace ρ).re)
    (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    (∑ h,μ.prob h*recordDistance (O h) O0 S P ρ ρ)≤δ*(queryDepth P : ℝ)*(Matrix.trace ρ).re := by
  exact Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.adaptive_query_hybrid μ O O0 S δ hδ hlocal P ρ hρ

/-- Marked-column agreement bounds the average trace distance after an oracle query. -/
theorem consume_local_query_bound_of_marked_columns {D N : ℕ} (hN : 0<N)
    (address : Fin D → Option (Fin N)) (U : Fin N → Operator D) (V : Operator D)
    (hU : ∀ w,U w∈Matrix.unitaryGroup (Fin D) ℂ) (hV : V∈Matrix.unitaryGroup (Fin D) ℂ)
    (hcol : ∀ w j,address j≠some w → ∀ i,U w i j=V i j)
    (ρ : Operator D) (hρ : ρ.PosSemidef) :
    (∑ w,(1/(N : ℝ))*(Matrix.traceNorm (U w*ρ*(U w).conjTranspose-V*ρ*V.conjTranspose)/2))≤
      (2/Real.sqrt N)*(Matrix.trace ρ).re := by
  exact Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.local_query_bound_of_marked_columns hN address U V hU hV hcol ρ hρ

/-- Query and support budgets bound the joint marked-prior transcript distance. -/
theorem consume_marked_joint_support_bound {Θ : Type} [Fintype Θ] [DecidableEq Θ] {D R N : ℕ}
    (π : FinDist Θ) (hN : 0<N) (address : Bool → Fin D → Option (Fin N))
    (U : Θ → Fin N → Bool → Operator D) (V : Bool → Operator D)
    (hU : ∀ θ w mode,U θ w mode∈Matrix.unitaryGroup (Fin D) ℂ)
    (hV : ∀ mode,V mode∈Matrix.unitaryGroup (Fin D) ℂ)
    (hcol : ∀ θ mode w j,address mode j≠some w → ∀ i,U θ w mode i j=V mode i j)
    (S : (Θ × Fin N) → ℝ → Fin R) (B : ℝ → Fin R) (P : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Program D R)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re=1)
    (bad : (Θ × Fin N) → ℝ → Prop) (hS : ∀ h a,¬bad h a → S h a=B a) (s : ℕ) (v : ℝ)
    (hv : ∀ a,(∑ h∈Finset.univ.filter (fun h => bad h a),(jointMarkedPrior π N hN).prob h)≤v)
    (hc : ∀ p : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.Path P, (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathCharge P p).2 ≤ s) :
    (∑ hp,|(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw (jointMarkedPrior π N hN)
      (fun h => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathLaw
        (fun mode => oracleChannel (U h.1 h.2 mode) (hU h.1 h.2 mode)) (S h) P ρ hρ htrace)).prob hp-
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript.jointLaw (jointMarkedPrior π N hN)
        (fun _ => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.pathLaw (fun mode => oracleChannel (V mode) (hV mode)) B P ρ hρ htrace)).prob hp|)/2≤
      4*(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.queryDepth P : ℝ)/Real.sqrt N+(s : ℝ)*v := by
  exact Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport.marked_joint_support_bound π hN address U V hU hV hcol S B P ρ hρ htrace bad hS s v hv hc

/-- Zero-budget query execution has a failure result, rather than a successful source record. -/
theorem zero_query_budget_failure {D R : ℕ} (mode : Bool) :
    finishPath (.query mode (.halt : Program D R)) 0 0 () = none := rfl

/-- The finite path type retains every support outcome, including outcomes of zero probability. -/
theorem full_support_alphabet {D R : ℕ} (angle : ℝ) :
    Fintype.card (Path (.support angle (fun _ : Fin R => (.halt : Program D R)))) = R := by
  change Fintype.card ((o : Fin R) × Unit) = R
  let e : ((o : Fin R) × Unit) ≃ Fin R :=
    { toFun := Sigma.fst
      invFun := fun o => ⟨o, ()⟩
      left_inv := by intro ⟨o, u⟩; cases u; rfl
      right_inv := by intro o; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin R)

/-- A non-selected support outcome remains in the path type and has exactly zero map. -/
theorem zero_weight_support_record {D : ℕ} (O : Bool → QuantumChannel D D)
    (ρ : Operator D) (angle : ℝ) :
    pathMap O (fun _ => (0 : Fin 2))
      (.support angle (fun _ => (.halt : Program D 2))) ⟨(1 : Fin 2), ()⟩ ρ = 0 := by
  erw [pathMap_support_apply]
  norm_num

/-- The raw coarsening identity also retains arbitrary failure rewards on a zero input. -/
theorem zero_input_coarsening {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (q s : ℕ) (f : Option (Path P) → ℝ) :
    (∑ p, (Matrix.trace (pathMap O S (truncateProgram P q s) p (0 : Operator D))).re *
      f (finishPath P q s p)) =
    ∑ p, (Matrix.trace (pathMap O S P p (0 : Operator D))).re * f (budgetOutcome P q s p) :=
  truncate_weight_sum O S P q s 0 f

end QatlibTests.FiniteSupportRegression
