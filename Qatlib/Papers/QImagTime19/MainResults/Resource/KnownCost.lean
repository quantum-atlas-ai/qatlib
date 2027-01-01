/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost
public import Qatlib.Papers.QImagTime19.MainResults.Resource.LatticeCircuit
public import Qatlib.Papers.QImagTime19.MainResults.Resource.LocalCircuit

@[expose] public section

/-!
# Counting the implemented QITE gate lists and their local tables

The number of terms is bounded from their actual site incidences.
The global result uses the integer support ceiling and the local
result uses a single ordering of the terms. A table entry, a slot
in a dense coefficient sweep and a native instruction each contribute
one unit to the displayed size bound. This convention gives separate
upper bounds on all three quantities. Finite-precision arithmetic
and state preparations are outside these counts.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.KnownCost

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator
open LocalSupport LocalFilter LatticeSupport CorrelationStep
open Synthesis Sequence EmptySupport
open LayerColoring LayerGeometry LatticeEvolution LocalCircuit PauliWords DenseWork

variable {N d m : ℕ}

/-- Count each nonempty term using at least one of its physical sites. -/
theorem term_count {S : Fin m → Finset (Fin N)} {r : ℕ}
    (hne : ∀ i, (S i).Nonempty) (hr : Incidence S r) : m ≤ N * r := by
  let T (x : Fin N) := Finset.univ.filter fun i => x ∈ S i
  have h : Finset.univ ⊆ Finset.univ.biUnion T := by
    intro i _
    obtain ⟨x,hx⟩ := hne i
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  calc
    _ = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ _ := Finset.card_le_card h
    _ ≤ ∑ x, (T x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x : Fin N, r := Finset.sum_le_sum fun x _ => hr x
    _ = _ := by simp

/-- Combined sizes for the actual sequence of support sets and one
execution of the supplied native gate list. -/
def size (T : ℕ → Finset (Fin N)) (L : ℕ) (w : List (ReflectionGate N)) :=
  requests T L + (∑ t ∈ Finset.range L, Fintype.card (Slots (Word (T t).card))) +
    GateCount (reflectionCompile w)

/-- Each per-step size is controlled by the maximum physical support. -/
theorem size_le {T : ℕ → Finset (Fin N)} {L q : ℕ} {w : List (ReflectionGate N)}
    (hq : ∀ t < L, (T t).card ≤ q) (hg : GateCount (reflectionCompile w) ≤ L * gateBudget q) :
    size T L w ≤ GlobalCost.volume L q := by
  unfold size GlobalCost.volume
  rw [Nat.mul_add, Nat.mul_add]
  refine Nat.add_le_add (Nat.add_le_add (request_bound hq) ?_) hg
  calc
    _ ≤ ∑ _t ∈ Finset.range L, Fintype.card (Slots (Word q)) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [full,full]
      exact Nat.pow_le_pow_right (by decide) (hq t (Finset.mem_range.mp ht))
    _ = _ := by simp

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)} {C β ε : ℝ} {k n D r : ℕ}

/-- The quasi-polynomial size bound and the global vector error hold
for a common legal circuit without additional wires. -/
theorem global (i : Fin N)
    (hs : ∀ j, Supported (S j) (H j)) (hk : ∀ j, (S j).card ≤ k)
    (hH : ∀ j, ‖H j‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq H (β / n) ψ t)) :
    let T := LocalSolver.regions p S (radius C n m ε)
    ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      (size T (n*m) w : ℝ) ≤ 770 * GlobalCost.curve (GlobalCost.exponent C ε k d) d (n*m) ∧
      ‖trotterSeq H (β / n) ψ (n*m) - output w ψ‖ ≤ ε := by
  intro T
  obtain ⟨gs,_,hl,hq,_,hb,_,he⟩ :=
    LatticeCircuit.global_circuit i hs hk hH hψ hC hn hβ ht hε hc
  have hsize (t : ℕ) (_ : t < n*m) : (T t).card ≤ GlobalCost.sites N k d n m C ε := by
    apply le_min
    · simpa using Finset.card_le_univ (T t)
    · exact (neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _))
  refine ⟨schedule gs (n*m),hl,hq,?_,he⟩
  exact (Nat.cast_le.mpr (size_le hsize hb)).trans
    (GlobalCost.global_bound N k d hC hε hn (Nat.pos_of_neZero m))

/-- The local construction gives linear dependence on N at fixed
geometry, precision and number of rounds, including all local tables.
The order is selected before the state and observables are supplied. -/
theorem local_linear (s : ℕ) (hn : 0 < n) (hC : 0 < C) (hε : 0 < ε)
    (hne : ∀ i, (S i).Nonempty) (hk : ∀ i, (S i).card ≤ k)
    (hd : ∀ i, Diameter p (S i) D) (hr : Incidence S r) :
    let v := DensityRadius.radius C n k r d D s ε
    let q := k * (2 * ⌊v⌋₊ + 1)^d
    ∃ π : Equiv.Perm (Fin m),
      ∀ H : Fin m → Matrix (Bits N) (Bits N) ℂ, (∀ i, Supported (S i) (H i)) →
      (∀ i, ‖H i‖ ≤ 1) → ∀ ψ : State (Bits N), ‖ψ‖ = 1 →
      ∀ β : ℝ, 0 ≤ β → 2 * β ≤ n →
      (∀ t < n*m, Clustering p C (trotterSeq (H ∘ π) (β / n) ψ t)) →
      ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
        size (LocalSolver.regions p (S ∘ π) v) (n*m) w ≤ N * (n * r * (770 * 64 ^ q)) ∧
        ∀ connected, MarginalsWithin connected
          (trotterSeq (H ∘ π) (β / n) ψ (n*m)) (output w ψ) s ε := by
  intro v q
  obtain ⟨π,hπ⟩ := local_circuit s hn hC hε hne hk hd hr
  refine ⟨π,?_⟩
  intro H hs hH ψ hψ β hβ ht hc
  obtain ⟨gs,hg,_,hl,hq,hb,_,he⟩ := hπ H hs hH ψ hψ β hβ ht hc
  refine ⟨schedule gs (n*m),hl,hq,?_,he⟩
  have hs' (t : ℕ) (h : t < n*m) : (LocalSolver.regions p (S ∘ π) v t).card ≤ q :=
    (hg t h).2.2.2
  refine (size_le hs' hb).trans ?_
  unfold GlobalCost.volume
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left n (term_count hne hr)) (DenseWork.total q)).trans ?_
  exact le_of_eq (by ring)

end Qatlib.Papers.QImagTime19.MainResults.Resource.KnownCost
