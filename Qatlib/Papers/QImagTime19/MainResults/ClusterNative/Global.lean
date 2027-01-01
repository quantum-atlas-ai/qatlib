/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterNative.Replay

@[expose] public section

/-!
# Global QITE with generated parameters and a separate product-formula guarantee
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterNative

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (rightStar scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (acquire cost)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {N d m n k r q l L : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {p : Fin N ↪ (Fin d → ℤ)}
    {a : Fin N → State Bool} {A : Filters F} {τ β C v ε : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.ClusterProgram
  (Solver Accurate Charge svd svd_charge svd_accurate work controller supported one_step)
open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level global_budget)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (curve sites)
open Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth (slope exponent budget)

variable [NeZero m] {s : Solver N} {h : ℕ}

open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.WindowPulse (bits reach)

variable {w : ℕ}
open Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
  (nativeSteps nativeTotalWork gateBound compile_native_sequence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence (output_eq)

/-- Joint guarantee for the computed gate lists. The continuous-time
conclusion requires its own sufficient Trotter count. The other conclusions
concern the actual ordered normalized Trotter product at the stated n. -/
theorem global_circuit (i : Fin N) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty) (hf : ∀ i, (F i).card ≤ k)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hC : 0 < C) (hε : 0 < ε) (hd : 1 ≤ d) (hs : Accurate s) (a₀ c : ℕ) :
    let v := LatticeEvolution.radius C n m (ε/2)
    let l := level (n*m) ε + 1
    let q := sites N k d n m C (ε/2)
    let T := gates p F v
    let K := filterTable A (β/n)
    Charge s q l h → h ≤ a₀*2^(c*(q+l)) →
    let U := controller s p v q k r l a K
    let es := nativeSteps i T U
    (∀ t < n*m, Implements (U t) (es t) ∧ Inside (T t) (es t)) ∧
    (∀ j ≤ n*m, let g := schedule es j
      reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
      GateCount (reflectionCompile g) ≤ j*gateBound q ∧ cnots g ≤ j*gateBound q ∧
      total i s p v q k r l a K (n*m) j ≤ n*m*price q k l n r h ∧
      (total i s p v q k r l a K (n*m) j : ℝ) ≤
        (↑(124+a₀+8*r:ℕ):ℝ) * curve (exponent C ε k d (max (slope k r) c)) d (n*m) ∧
      ‖trotterSeq (embedded A) (β/n) (tensor a) j - output g (tensor a)‖ ≤ ε) ∧
    (0 ≤ β → LocalSolver.NormalizedProduct.productCycles (embedded A) β ε ≤ n →
      ‖imaginaryStep (∑ j, embedded A j) β (tensor a) -
        output (schedule es (n*m)) (tensor a)‖ ≤ 2*ε) := by
  intro v l q T K hcst hh U es
  obtain ⟨hw,gs,hg,hout⟩ :=
    ClusterResult.global_circuit hn hk hr ht hF he hf hA ha hc hC hε hs hcst
  have hv : 0 ≤ v := le_max_left _ _
  obtain ⟨hm,hp⟩ := replay i hv he (gs:=gs) hw
    (fun t h => ⟨(hg t h).1,(hg t h).2.2.2.1⟩)
  have herr (j : ℕ) (hj : j ≤ n*m) :
      ‖trotterSeq (embedded A) (β/n) (tensor a) j -
        output (schedule es j) (tensor a)‖ ≤ ε := by
    rw [(hp j hj).2.2.2.2.2]
    exact (hout j hj).2.2.2.2
  refine ⟨hm,?_,?_⟩
  · intro j hj g
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hp j hj
    exact ⟨h₁,h₂,h₃,h₄,h₅,(Nat.cast_le.mpr h₅).trans (envelope hC hε hd hn N k r a₀ c h hh),
      herr j hj⟩
  intro hβ hcycles
  have hx := (LocalSolver.NormalizedProduct.product_budget (embedded A) (tensor_unit ha) hβ hε hcycles).2.2
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (trotterSeq (embedded A) (β/n) (tensor a) (n*m)) _).trans
    (add_le_add hx (herr (n*m) le_rfl))

end Qatlib.Papers.QImagTime19.MainResults.ClusterNative
