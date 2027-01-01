/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.TerminalData
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.TableProgram
public import Qatlib.Papers.QImagTime19.MainResults.Resource.KnownCost

@[expose] public section

/-!
# Input acquisition and a single terminal output circuit

For the local objective of arXiv:1901.07653v3, Eqs. (37)–(38),
we count acquiring the information used to determine a terminal output
and one execution of that output program. The choice of a compatible
program is existential. Its parameter selection is not costed here.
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

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Resource CorrelationStep
variable {k d : ℕ}

/-- Compatibility is a condition on the computed packet alone. -/
def Packet.matches (d : Packet N) (z : State (Bits N)) : Prop :=
  (∀ j, d.singles j = table z {j}) ∧ d.joint = table z d.region

/-- Number of reported complex moment values. -/
def Packet.size (d : Packet N) : ℕ :=
  (∑ i : Fin N, Fintype.card (Label {i})) + Fintype.card (Label d.region)

/-- Counted acquisition plus one circuit execution has a quadratic
system-size ceiling with coefficients independent of N. -/
theorem local_total {u b j : ℕ}
    (hc : u ≤ gatherWork N w r b) (hg : j ≤ N * gateBudget 1 + gateBudget k) :
    u + j ≤ (N+1)^2 * (gatherWork 1 w r b + gateBudget 1 + gateBudget k) := by
  have hn : N ≤ (N+1)^2 := by nlinarith
  have hk : 1 ≤ (N+1)^2 := by nlinarith
  refine (Nat.add_le_add (hc.trans (gather_quadratic _ _ _ _)) hg).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ hn)
    (by simpa using Nat.mul_le_mul_right (gateBudget k) hk)) _

/-- Given the original product input and local filters, the terminal
procedure computes the data for a single native circuit that is valid
simultaneously for all compatible normalized targets. Its count includes
both passes of the acquisition procedure and one execution. -/
theorem terminal_program {p : Fin N ↪ (Fin d → ℤ)} {C ε : ℝ} (i : Fin N) (s : ℕ)
    (ha : ∀ j, ‖a j‖ = 1) (hw : Width S w) (hr : Incidence S r)
    (hC : 0 < C) (hε : 0 < ε)
    (hc : Clustering p C (trotterSeq (embedded A) τ (tensor a) (n*m))) :
    let y := trotterSeq (embedded A) τ (tensor a) (n*m)
    let out := gather h a A τ (n*m) s (ε/2)
    let b := budget d C (copies s (ε/2) : ℝ)⁻¹
    let k₀ := blockBudget d C s (ε/2) + 1
    out.value.matches y ∧ out.value.size ≤ 4*N + 4^b ∧ out.work ≤ gatherWork N w (n*r) b ∧
    ∃ word : List (ReflectionGate N), reflectionLegal word ∧ QueryCount (reflectionCompile word) = 0 ∧
      GateCount (reflectionCompile word) ≤ N * gateBudget 1 + gateBudget k₀ ∧
      out.work + GateCount (reflectionCompile word) ≤
        (N+1)^2 * (gatherWork 1 w (n*r) b + gateBudget 1 + gateBudget k₀) ∧
      ∀ z : State (Bits N), ‖z‖ = 1 → out.value.matches z →
        ∀ connected, MarginalsWithin connected z (Sequence.output word (tensor a)) s ε := by
  intro y out b k₀
  have hx := tensor_unit ha
  have hp : ProductClustering.Product (tensor a) := ⟨fun i => amp (a i), fun _ => rfl⟩
  have hy : ‖y‖ = 1 := trotterSeq_norm_eq_one _ _ hx _
  have he : out.value = targetPacket y s (ε/2) := gather_value h a A τ ha _ _ _
  have hb : (selected s (ε/2) y).card ≤ b := selected_size s (ε/2) hC hy hc
  have ht : out.work ≤ gatherWork N w (n*r) b :=
    gather_work h a A τ ha hw hr le_rfl s (ε/2) hb
  obtain ⟨hs,word,hl,hq,hg,hall⟩ := table_program i s hC hε hx hp hy hc
  rw [he]
  refine ⟨⟨fun _ => rfl,rfl⟩, hs, ht, word, hl, hq, hg, local_total ht hg, ?_⟩
  exact fun z hz hz' => hall z hz hz'.1 hz'.2

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
