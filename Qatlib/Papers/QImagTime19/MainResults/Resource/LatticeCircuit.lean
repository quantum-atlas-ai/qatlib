/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
public import Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

/-!
# A physical QITE gate list with the global error guarantee

The step matrices supplied by the lattice proof of Eq. (26) are
synthesized on the original register. The budget for Eq. (36) uses the
integer lattice support, including both directions on each axis. All
costs here refer to execution of a known gate list. No classical
reconstruction time, tomography cost or finite precision synthesis
is inferred from the existence of that list.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.LatticeCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open LocalSupport

variable {N : ℕ}
open scoped Matrix.Norms.L2Operator
open LocalFilter LatticeSupport CorrelationStep LatticeEvolution
open Synthesis Sequence EmptySupport

variable {d m : ℕ} [NeZero m]
variable {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
variable {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C : ℝ}

/-- Compile the actual global approximation to at most nm local gate
budgets without extra wires. The same schedule carries both the final
state bound and its gate count. The existing wire i is used only as
a fallback location for a phase when the selected region is empty. -/
theorem global_circuit (i : Fin N) {k n : ℕ} {β ε : ℝ}
    (hs : ∀ j, Supported (S j) (H j)) (hk : ∀ j, (S j).card ≤ k)
    (hH : ∀ j, ‖H j‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β / n) ψ s)) :
    let v := radius C n m ε
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let sites := fun s => neighborhood p (S (index m s)) v
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ s < n*m, Inside (physical i (sites s)) (gs s) ∧
        (gs s).length ≤ gateBudget (sites s).card ∧
        (sites s = ∅ → (gs s).length = 1 ∧ cnots (gs s) = 0)) ∧
      let w := schedule gs (n*m)
      reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) = (∑ s ∈ Finset.range (n*m), (gs s).length) ∧
      GateCount (reflectionCompile w) ≤ (n*m)*gateBudget q ∧ cnots w ≤ (n*m)*gateBudget q ∧
      ‖trotterSeq H (β / n) ψ (n*m) - output w ψ‖ ≤ ε := by
  intro v q sites
  obtain ⟨U,hu,hf⟩ := global_error hs hk hH hψ hC hn hβ ht hε hc
  obtain ⟨gs,hg,hr⟩ := compile_sequence (U := U) (S := sites) (q := q) (L := n*m) i
    (fun s h => (hu s h).1) (fun s h => (hu s h).2.2.1)
  obtain ⟨hl,hq,he,hb,htwo,ho⟩ := hr (n*m) le_rfl
  refine ⟨gs,fun s h => (hg s h).2,hl,hq,he,hb,htwo,?_⟩
  rw [ho]
  exact hf

end Qatlib.Papers.QImagTime19.MainResults.Resource.LatticeCircuit
