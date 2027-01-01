/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.DensityEvolution
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Sequence
public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable

@[expose] public section

/-!
# Physical QITE circuits for the local error guarantee

A single circuit on the original wires attains the local accuracy
target on all test regions. Each update is the polar rule for the
domain Hamiltonian and the moments of the ideal input marginal.
The moment count is a data requirement. It makes no assertion that
an ideal input table can be measured from an approximate state at
that cost.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.LocalCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator
open LocalSupport LocalFilter LatticeSupport CorrelationStep
open Synthesis Sequence EmptySupport
open PauliTable LayerGeometry LayerColoring ReadoutCone

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {C ε : ℝ} {n k r D : ℕ}

/-- Total number of entries of the full Pauli tables in temporal order. -/
def requests (T : ℕ → Finset (Fin N)) (L : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, Fintype.card (Label (T t))

theorem request_bound {T : ℕ → Finset (Fin N)} {L q : ℕ}
    (h : ∀ t < L, (T t).card ≤ q) : requests T L ≤ L * 4^q := by
  calc
    _ ≤ ∑ _t ∈ Finset.range L, 4^q := by
      apply Finset.sum_le_sum
      intro t ht
      rw [entries]
      exact Nat.pow_le_pow_right (by decide) (h t (Finset.mem_range.mp ht))
    _ = _ := by simp

/-- The ordered table of Pauli moments specifies each controller matrix. -/
theorem by_moments (p : Fin N ↪ (Fin d → ℤ)) (S : Fin m → Finset (Fin N)) (v : ℝ)
    (H : Fin m → Matrix (Bits N) (Bits N) ℂ) (τ : ℝ) (ψ : State (Bits N)) (t : ℕ) :
    let T := gates p S v t
    let data := moments T (marginal T (trotterSeq H τ ψ t))
    LocalReadout.controller p S v H τ ψ t =
      LocalSolver.update T (LocalSolver.localTerm T (H (LatticeEvolution.index m t))) τ
        (reconstruct T data) := by
  intro T data
  unfold data
  rw [recovery]
  rfl

/-- The execution and exact-table budgets refer to the same sequence of
supports. The total number of terms enters only as a linear prefactor
when the local parameters and number of rounds are fixed. -/
theorem local_circuit (s : ℕ) (hn : 0 < n) (hC : 0 < C) (hε : 0 < ε)
    (hne : ∀ i, (S i).Nonempty) (hk : ∀ i, (S i).card ≤ k)
    (hd : ∀ i, Diameter p (S i) D) (hr : Incidence S r) :
    let v := DensityRadius.radius C n k r d D s ε
    let q := k * (2 * ⌊v⌋₊ + 1)^d
    ∃ π : Equiv.Perm (Fin m),
      ∀ H : Fin m → Matrix (Bits N) (Bits N) ℂ, (∀ i, Supported (S i) (H i)) →
      (∀ i, ‖H i‖ ≤ 1) → ∀ ψ : State (Bits N), ‖ψ‖ = 1 →
      ∀ β : ℝ, 0 ≤ β → 2 * β ≤ n →
      (∀ t < n*m, Clustering p C (trotterSeq (H ∘ π) (β / n) ψ t)) →
      let T := gates p (S ∘ π) v
      let U := LocalReadout.controller p (S ∘ π) v (H ∘ π) (β / n) ψ
      ∃ gs : ℕ → List (ReflectionGate N),
        (∀ t < n*m, Implements (U t) (gs t) ∧ Inside (T t) (gs t) ∧
          (gs t).length ≤ gateBudget (T t).card ∧ (T t).card ≤ q) ∧
        requests T (n*m) ≤ n*m * 4^q ∧
        let w := schedule gs (n*m)
        reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
        GateCount (reflectionCompile w) ≤ n*m * gateBudget q ∧ cnots w ≤ n*m * gateBudget q ∧
        ∀ connected, MarginalsWithin connected
          (trotterSeq (H ∘ π) (β / n) ψ (n*m)) (output w ψ) s ε := by
  intro v q
  obtain ⟨π,hπ⟩ := DensityEvolution.local_error s hn hC hε hne hk hd hr
  refine ⟨π,?_⟩
  intro H hs hH ψ hψ β hβ ht hc T U
  obtain ⟨hu,hf⟩ := hπ H hs hH ψ hψ β hβ ht hc
  have hq (t : ℕ) (h : t < n*m) : (T t).card ≤ q := (hu t h).2.2.trans (min_le_right _ _)
  obtain ⟨i,_⟩ := hne (LatticeEvolution.index m 0)
  obtain ⟨gs,hg,hg'⟩ := compile_sequence (U := U) (S := T) i (fun t h => (hu t h).1) hq
  obtain ⟨hl,ho,_,hb,htwo,hout⟩ := hg' _ le_rfl
  refine ⟨gs,?_,request_bound hq,hl,ho,hb,htwo,?_⟩
  · intro t h
    have hn' : (T t).Nonempty := (hne _).mono (subset_neighborhood p _ (DensityRadius.nonneg hC))
    obtain ⟨hi,hw,hs',_⟩ := hg t h
    rw [physical, ite_eq_left hn'] at hw
    exact ⟨hi,hw,hs',hq t h⟩
  · rw [hout]
    exact hf

end Qatlib.Papers.QImagTime19.MainResults.Resource.LocalCircuit
