/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Compile

@[expose] public section

/-!
# High-temperature QITE for all bounded-size regions from local inputs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowResult

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

variable [NeZero m] {F : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_value product_work)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (domain matrixCost)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)

variable {S T : Finset (Fin N)} {a : Fin N → State Bool} {A : Filters F}
    {q l : ℕ} {β : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (QueryCount GateCount)
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis
open Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
open Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport

open Qatlib.Papers.QImagTime19.MainResults.WindowProgram
  (controller physical table_bound work pulseCost gate_size time_step controller_eq data)
open Qatlib.Papers.QImagTime19.MainResults.WindowPulse (bits reach)

/-- The same program for every requested region. Its readout tolerance,
support size, singular vector dimension and added per-update arithmetic
are independent of the system and term counts. The chronological order
is chosen before specifying the coefficients or product state. -/
theorem local_circuit (s : ℕ) (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (hC : 0 < C) (hε : 0 < ε)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w) :
    let v := reach C n k r d w s ε
    let l := bits (v / (4*C))
    let q := k * (2*⌊v⌋₊+1)^d
    ∃ π : Equiv.Perm (Fin m), ∀ A : Filters F, (∀ i, ‖A i‖ ≤ 1) →
      ∀ a : Fin N → State Bool, (∀ i, ‖a i‖ = 1) →
      ∀ β : ℝ, 192*k*r*|β| ≤ 1 →
      (∀ t < n*m, Clustering p C (trotterSeq (embedded A ∘ π) (β/n) (tensor a) t)) →
      let T := gates p (F ∘ π) v
      let K := filterTable (S := F ∘ π) (fun i => A (π i)) (β/n)
      let U := controller p v q w l a K
      work p v q w l a K (n*m) ≤ n*m * pulseCost q w d l n r ∧
      (∀ t < n*m, Fintype.card (Space (T t)) ≤ 2^q) ∧
      ∃ gs : ℕ → List (ReflectionGate N),
        (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
          (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q) ∧
        let g := schedule gs (n*m)
        reflectionLegal g ∧ QueryCount (reflectionCompile g) = 0 ∧
        GateCount (reflectionCompile g) ≤ n*m * gateBudget q ∧ cnots g ≤ n*m * gateBudget q ∧
        ∀ connected, MarginalsWithin connected
          (trotterSeq (embedded A ∘ π) (β/n) (tensor a) (n*m)) (output g (tensor a)) s ε := by
  intro v l q
  obtain ⟨π,level,hl⟩ := LayerColoring.order p v hF hf n
  refine ⟨π,?_⟩
  intro A hA a ha β ht hc T K U
  let B : Filters (F ∘ π) := fun i => A (π i)
  have hv : 0 ≤ v := (show 0 ≤ 4*C by positivity).trans (le_max_left _ _)
  have he' (i : Fin m) : ((F ∘ π) i).Nonempty := he (π i)
  have hf' (i : Fin m) : ((F ∘ π) i).card ≤ k := hf (π i)
  have hd' (i : Fin m) : Diameter p ((F ∘ π) i) w := hd (π i)
  have hA' (i : Fin m) : ‖B i‖ ≤ 1 := hA (π i)
  have hq (t : ℕ) (_ : t < n*m) : (T t).card ≤ q := gate_size hf' p v t
  have hr' := WindowProgram.permuted hF π
  obtain ⟨hw,hs,gs,hg,hout⟩ := WindowProgram.physical hv he' hr' hq B (β/n) a w l
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hout (n*m) le_rfl
  refine ⟨hw,hs,gs,hg,h₁,h₂,h₃,h₄,?_⟩
  rw [h₅]
  have hρ := table_bound hn hk hr ht hr' he' hf' hd' hA' ha hq l
  have hu := WindowPulse.table_error hC hε (tensor_unit ha) (embedded_support B)
    he' hd' (embedded_norm hA') (time_step hn hk hr ht) hc
    (show v = reach C n k r d w s ε from rfl) hl (data p T q w l a K) hρ
  rw [controller_eq hv]
  exact hu

end Qatlib.Papers.QImagTime19.MainResults.WindowResult
