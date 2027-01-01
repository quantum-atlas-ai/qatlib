/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.TerminalScan

@[expose] public section

/-!
# Complete terminal data with no target-state input

A single input computation determines the two rounds of local
information needed for the terminal marginal construction associated
to arXiv:1901.07653v3, Eqs. (37)–(38). The count includes the adaptive
choice of the joint support.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter LatticeSupport LocalSolver
open LatticeEvolution (index)
open scoped Matrix.Norms.L2Operator

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

open Resource.DenseElimination Resource.PauliTable
open LayerColoring (Incidence)

open FinalSupport

variable (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool) (A : Filters S) (τ : ℝ)

/-- Four values per site, followed by the selected set and its joint
moment table. The support is an output of this record. -/
structure Packet (N : ℕ) where
  /-- Complete singleton moment tables. -/
  singles : ∀ i : Fin N, Label {i} → ℂ
  /-- The tested sites failing the near-purity cutoff. -/
  region : Finset (Fin N)
  /-- The joint moments on exactly that region. -/
  joint : Label region → ℂ

/-- Query the chosen region using the same local filters. -/
def complete (L : ℕ) (data : ∀ i : Fin N, Label {i} → ℂ) (E : Finset (Fin N)) :
    Run (Packet N) :=
  (acquire h a A τ L E).bind fun t => ⟨⟨data,E,t⟩,0⟩

/-- Gather singleton and joint tables at a given prefix, evaluating the
selection test from the previously computed records. -/
def gather (L s : ℕ) (ε : ℝ) : Run (Packet N) :=
  (scan h a A τ L (copies s ε : ℝ)⁻¹).bind fun d =>
    complete h a A τ L (fun i => (d i).1) (jointSites d)

/-- The ideal-data record is used only as a specification. -/
def targetPacket (x : State (Bits N)) (s : ℕ) (ε : ℝ) : Packet N :=
  ⟨fun i => table x {i}, selected s ε x, table x (selected s ε x)⟩

/-- The record computed from the physical input is precisely the record
that would have been obtained by reading the ideal target state. -/
theorem gather_value (ha : ∀ i, ‖a i‖ = 1) (L s : ℕ) (ε : ℝ) :
    (gather h a A τ L s ε).value =
      targetPacket (trotterSeq (embedded A) τ (tensor a) L) s ε := by
  rw [gather, Run.bind]
  dsimp only
  rw [joint_sites_eq h a A τ ha, scan_values h a A τ ha]
  simp only [complete, Run.bind, acquire_value h a A τ ha, targetPacket, table]

/-- Total work for a terminal record with at most b selected qubits. -/
def gatherWork (N w r b : ℕ) : ℕ :=
  N * (readoutWork N w r 1 + 281) + readoutWork N w r b

/-- The work bound uses one singleton calculation and one constant-size
decision per site, then one joint contraction. -/
theorem gather_work (ha : ∀ i, ‖a i‖ = 1) (hw : Width S w) (hr : Incidence S r)
    (hL : L ≤ n*m) (s : ℕ) (ε : ℝ) {b : ℕ}
    (hb : (selected s ε (trotterSeq (embedded A) τ (tensor a) L)).card ≤ b) :
    (gather h a A τ L s ε).work ≤ gatherWork N w (n*r) b := by
  rw [gather, Run.bind]
  dsimp only
  refine Nat.add_le_add (scan_work h a A τ hw hr hL _) ?_
  rw [joint_sites_eq h a A τ ha]
  exact acquire_work h a A τ hw hr hL _ hb

/-- The arithmetic cost of the terminal acquisition is at most quadratic
in the number of sites at fixed width, visit count and output block cap. -/
theorem gather_quadratic (N w r b : ℕ) :
    gatherWork N w r b ≤ (N+1)^2 * gatherWork 1 w r b := by
  unfold gatherWork readoutWork evaluationWork work
  ring_nf
  omega

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
