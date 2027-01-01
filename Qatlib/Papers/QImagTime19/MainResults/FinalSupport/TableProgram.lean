/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.LocalProgram
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.TerminalTables

@[expose] public section

/-!
# Terminal table sizes and execution cost at fixed local accuracy

For fixed lattice dimension, clustering length, readout size and error
tolerance, the sufficient terminal moment data and the execution cost
are both at most linear in the register size. The same program works
for all normalized states compatible with the data. These statements
require the specified target tables. They exclude preparing copies of
that target, inference from the Hamiltonian and classical synthesis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Resource Resource.PauliTable CorrelationStep

variable {N d s : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {C ε : ℝ}
  {x y z : State (Bits N)}

/-- Join two marginal estimates on the same readout family. -/
theorem combine {connected : Finset (Fin N) → Prop}
    (hxy : MarginalsWithin connected x y s (ε/2))
    (hyz : MarginalsWithin connected y z s (ε/2)) :
    MarginalsWithin connected x z s ε := by
  intro S hc hs
  have h₁ := hxy S hc hs
  have h₂ := hyz S hc hs
  rw [traceDist,RegisterAlignment.same_norm] at h₁ h₂ ⊢
  have h := Matrix.traceNorm_add_le (marginal S x - marginal S y) (marginal S y - marginal S z)
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

/-- Apply the output construction in N singleton slots and charge
the joint block only once. This requires no term-count estimate. -/
theorem by_sites (i : Fin N) (s : ℕ) (hC : 0 < C) (hε : 0 < ε)
    (hx : ‖x‖ = 1) (hp : ProductClustering.Product x) (hy : ‖y‖ = 1) (hc : Clustering p C y) :
    ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ N * gateBudget 1 + gateBudget (blockBudget d C s ε + 1) ∧
      ∀ connected, MarginalsWithin connected y (Sequence.output w x) s ε := by
  let _ : NeZero N := ⟨(Nat.zero_le i.val |>.trans_lt i.isLt).ne'⟩
  let S (j : Fin N) : Finset (Fin N) := {j}
  have hk (j : Fin N) : (S j).card ≤ 1 := by simp [S]
  obtain ⟨u,hu,hi⟩ := normalized hx hp
  have ho (j : Fin N) (hj : j ∉ active S) :
      (inner ℂ (u j) (act (qubit y j) (u j))).re = 1 :=
    (hj (mem_active.mpr ⟨j,Finset.mem_singleton_self _⟩)).elim
  obtain ⟨B,b,a,χ,hb,ha,ha',hχ,hfinal,hr⟩ := clustered_terminal s hC hε hy hc hu ho
  obtain ⟨U,hU,he⟩ := ordered le_rfl hu hi ha ha' hχ hfinal
  obtain ⟨gs,_,hl,hq,_,hg,_,hw⟩ := compile_ordered i (Nat.pos_of_neZero N) hk hb hU
  refine ⟨Sequence.schedule gs N,hl,hq,hg.trans ?_,?_⟩
  · exact Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ _) (gateBudget_mono (min_le_right _ _)))
      (gateBudget_mono (min_le_right _ _))
  · rw [hw,he]
    exact hr

/-- A single circuit works for the entire set of normalized targets
with the same singleton entries and selected joint table. Both costs
are bounded by a linear term and a term independent of N. -/
theorem table_program (i : Fin N) (s : ℕ) (hC : 0 < C) (hε : 0 < ε)
    (hx : ‖x‖ = 1) (hp : ProductClustering.Product x) (hy : ‖y‖ = 1) (hc : Clustering p C y) :
    let E := selected s (ε/2) y
    let b := budget d C (copies s (ε/2) : ℝ)⁻¹
    (∑ j : Fin N, Fintype.card (Label {j})) + Fintype.card (Label E) ≤ 4*N + 4^b ∧
    ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ N * gateBudget 1 + gateBudget (blockBudget d C s (ε/2) + 1) ∧
      ∀ z : State (Bits N), ‖z‖ = 1 → (∀ j, table y {j} = table z {j}) → table y E = table z E →
        ∀ connected, MarginalsWithin connected z (Sequence.output w x) s ε := by
  intro E b
  obtain ⟨w,hl,hq,hg,he⟩ := by_sites i s hC (half_pos hε) hx hp hy hc
  refine ⟨data_size s _ hC hy hc,w,hl,hq,hg,?_⟩
  intro z hz h₁ h₂ conn
  have hs : selected s (ε/2) z = E := (selected_eq s (ε/2) h₁).symm
  exact combine (same_tables s (half_pos hε) hz hy (fun j => (h₁ j).symm)
    (by rw [hs]; exact h₂.symm) conn) (he conn)

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
