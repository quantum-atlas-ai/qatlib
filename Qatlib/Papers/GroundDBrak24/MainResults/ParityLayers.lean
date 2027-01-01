/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.ChainProgram

/-!
# Odd and even sweeps on paths and cycles

In the one-based indexing of Eqs. (50)–(51) of [GroundDBrak24], the
first layer has bonds `2a−1`. These are precisely the zero-based bonds
`2i` below. The symmetric plan keeps their times at `t/(2M)`. The open
chain can have any size. For a cycle the two matchings require an even
number of sites.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.ParityLayers

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open BondEdges SegmentProgram RegisterTrotter ChainProgram BondCZ

variable {n m : ℕ}

/-- The odd-numbered bonds of the source, beginning with the first. -/
def oddLayer (E : Fin m → Edge n) (i : Fin ((m+1)/2)) : Edge n :=
  E ⟨2*i.val, by omega⟩

/-- The even-numbered bonds of the source, beginning with the second. -/
def evenLayer (E : Fin m → Edge n) (i : Fin (m/2)) : Edge n :=
  E ⟨2*i.val+1, by omega⟩

/-- The two layers are matchings separately. -/
def TwoLayers (E : Fin m → Edge n) : Prop :=
  Matching (oddLayer E) ∧ Matching (evenLayer E)

/-- Every bond is present exactly once in the two-layer Hamiltonian,
including the final bond when the number of bonds is odd. -/
theorem layers_sum (E : Fin m → Edge n) (Δ : ℝ) :
    hamiltonian (oddLayer E) Δ + hamiltonian (evenLayer E) Δ = hamiltonian E Δ := by
  let f : Fin ((m+1)/2) ⊕ Fin (m/2) → Fin m :=
    Sum.elim (fun i => ⟨2*i.val, by omega⟩) (fun i => ⟨2*i.val+1, by omega⟩)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (i|i) (j|j) h <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
          Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      omega
  have hs := Equiv.sum_comp (Equiv.ofBijective f hf) (fun i => (E i).term Δ)
  rw [Fintype.sum_sum_type] at hs
  exact hs

/-- Opening the chain removes the periodic contact, so two layers work
for both even and odd numbers of sites. -/
theorem line_matchings (n : ℕ) : TwoLayers (lineEdge n) := by
  constructor <;> intro i j hij <;>
    simp only [oddLayer, evenLayer, lineEdge, Edge.Apart, ne_eq, Fin.ext_iff] <;> omega

/-- For an even ring the last bond ends at the first site, and it is
disjoint from all other bonds of its own layer. -/
theorem ring_matchings (hn : 2 ≤ n) (he : Even n) : TwoLayers (ringEdge hn) := by
  obtain ⟨m, hm⟩ := he
  constructor <;> intro i j hij <;>
    simp only [oddLayer, evenLayer, ringEdge, Edge.Apart, ne_eq, Fin.ext_iff] <;>
    split_ifs <;> simp <;> omega

/-- The corrected odd half step of Eq. (51), in terms of the emitted gates. -/
theorem odd_half_execution (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E)
    (Δ t : ℝ) (M : ℕ) :
    Realizes (compile s Δ (layer (oddLayer E) (t/(2*M)))) (((m+1)/2) * s.cost)
      (HamiltonianEvolution (hamiltonian (oddLayer E) Δ) (t/(2*M))) :=
  matching_execution s _ h.1 _ _

/-- The full odd-even-odd segmentation with no adjacent half-step fusion. -/
def secondPlan (E : Fin m → Edge n) (t : ℝ) (M : ℕ) : Plan n :=
  strangPlan (oddLayer E) (evenLayer E) t M

/-- Exact circuit action and pair count of Eq. (50) on a two-layer chain. -/
theorem second_execution (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E)
    (Δ t : ℝ) (M : ℕ) :
    Realizes (compile s Δ (secondPlan E t M)) (M * ((2*((m+1)/2) + m/2) * s.cost))
      (strangStep (oddLayer E) (evenLayer E) Δ t M ^ M) :=
  strang_execution s _ _ h.1 h.2 Δ t M

/-- The true circuit's error against the whole Hamiltonian, after
accounting for both the half-layer times and the bond indices. -/
theorem second_error (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E)
    (Δ t : ℝ) (M : ℕ) (hM : 0 < M) :
    ‖reflectionProgramMatrix (compile s Δ (secondPlan E t M)) -
      HamiltonianEvolution (hamiltonian E Δ) t‖ ≤
      (|t|^3 / (M : ℝ)^2) *
        strangConstant (hamiltonian (oddLayer E) Δ) (hamiltonian (evenLayer E) Δ) := by
  have hs := strang_program_error s _ _ h.1 h.2 Δ t M hM
  rw [layers_sum] at hs
  exact hs

/-- Every emitted instruction acts only on the two addresses of the bond. -/
theorem word_support (s : Synthesis) (e : Edge n) (Δ t : ℝ) :
    ∀ g ∈ s.word Δ (e,t), reflectionGateWires g ⊆ {e.a, e.b} := by
  cases s with
  | fused => simp [Synthesis.word, Edge.word, BondProgram.xxzWord, reflectionGateWires]
  | separate =>
    simp [Synthesis.word, PauliFactors.splitPulses, PauliBond.pulses, PauliBond.emit,
      reflectionGateWires]

/-- Gate lists for different bonds of a matching have disjoint support.
The test applies to every pair of instructions across the two lists. -/
theorem matching_wires (s : Synthesis) (E : Fin m → Edge n) (h : Matching E)
    (Δ t : ℝ) (i j : Fin m) (hij : i ≠ j) :
    ∀ g ∈ s.word Δ (E i,t), ∀ g' ∈ s.word Δ (E j,t),
      Disjoint (reflectionGateWires g) (reflectionGateWires g') := by
  have hd : Disjoint ({(E i).a, (E i).b} : Finset _) {(E j).a, (E j).b} := by
    obtain ⟨haa,hab,hba,hbb⟩ := h i j hij
    simp [haa.symm, hab.symm, hba.symm, hbb.symm]
  intro g hg g' hg'
  exact hd.mono (word_support s _ Δ t g hg) (word_support s _ Δ t g' hg')

/-- The first-order cycle uses `3nM` CZ gates with fused bonds, or `6nM`
with the separate rotations, at the same first-order error. -/
theorem ring_first_cz (s : Synthesis) (hn : 2 ≤ n) (Δ t : ℝ) (M : ℕ) (hM : 0 < M) :
    let E := ringEdge hn
    let gs := translate (compile s Δ (firstPlan E t M))
    czCount gs = M * (n * s.cost) ∧
    ‖program gs - HamiltonianEvolution (hamiltonian E Δ) t‖ ≤
      t^2 / (2*M) * commutatorSum (fun i => (E i).term Δ) := by
  intro E gs
  have h := first_execution s E Δ t M
  refine ⟨h.cz.2.1, ?_⟩
  unfold gs
  rw [(translate_spec h.1).2.1]
  exact first_error s E Δ t M hM

/-- For a ring of `2m` sites the symmetric schedule uses `3m` bond
evolutions per segment. This includes the periodic edge in the even sweep. -/
theorem ring_second_cz (s : Synthesis) (hn : 2 ≤ n) (he : Even n) (Δ t : ℝ)
    (M : ℕ) (hM : 0 < M) :
    let E := ringEdge hn
    let gs := translate (compile s Δ (secondPlan E t M))
    czCount gs = M * (3*(n/2) * s.cost) ∧
    ‖program gs - HamiltonianEvolution (hamiltonian E Δ) t‖ ≤
      (|t|^3 / (M : ℝ)^2) *
        strangConstant (hamiltonian (oddLayer E) Δ) (hamiltonian (evenLayer E) Δ) := by
  intro E gs
  have h := second_execution s E (ring_matchings hn he) Δ t M
  refine ⟨h.cz.2.1.trans ?_, ?_⟩
  · obtain ⟨k,hk⟩ := he
    rw [show 2*((n+1)/2) + n/2 = 3*(n/2) by omega]
  · unfold gs
    rw [(translate_spec h.1).2.1]
    exact second_error s E (ring_matchings hn he) Δ t M hM

/-- On an open chain the second sweep contains just `(n−1)/2` bonds.
In particular an even open chain has one fewer bond per symmetric segment
than the corresponding ring. -/
theorem line_second_cz (s : Synthesis) (n : ℕ) (Δ t : ℝ) (M : ℕ) (hM : 0 < M) :
    let E := lineEdge n
    let gs := translate (compile s Δ (secondPlan E t M))
    czCount gs = M * ((2*(n/2)+(n-1)/2) * s.cost) ∧
    ‖program gs - HamiltonianEvolution (hamiltonian E Δ) t‖ ≤
      (|t|^3 / (M : ℝ)^2) *
        strangConstant (hamiltonian (oddLayer E) Δ) (hamiltonian (evenLayer E) Δ) := by
  intro E gs
  have h := second_execution s E (line_matchings n) Δ t M
  refine ⟨h.cz.2.1.trans ?_, ?_⟩
  · rw [show (n-1+1)/2 = n/2 by omega]
  · unfold gs
    rw [(translate_spec h.1).2.1]
    exact second_error s E (line_matchings n) Δ t M hM

end Qatlib.Papers.GroundDBrak24.MainResults.ParityLayers
