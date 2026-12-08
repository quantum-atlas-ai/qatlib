/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Finset.NoncommProd
public import Qatlib.Papers.RamseyAdiab11.MainResults.Encoding.SourceGraphEncoding
public import Qatlib.Papers.RamseyAdiab11.MainResults.QMA.SourceQMA

@[expose] public section

/-!
# Projector terms of the Ramsey problem Hamiltonian

The computational basis is indexed by simple graphs, using the off-diagonal edge encoding
of [GaitanClark2012], Eq. (1). The clique and independent-set terms at Eq. (6) are products
of commuting edge-bit projections, with operator norm one and binary matrix entries.

[Fixed arXiv edition](https://arxiv.org/abs/1103.1345v3)
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators Classical Matrix.Norms.L2Operator
open Qatlib.Papers.RamseyAdiab11.MainResults.Encoding (graphEdgeEquiv)
open Qatlib.Papers.RamseyAdiab11.MainResults.QMA (edgeSupport)

namespace Qatlib.Papers.RamseyAdiab11.MainResults

variable {N : ℕ}

/-- The bit of the computational-basis graph string at the given unordered edge. -/
noncomputable def edgeBit (e : Sym2 (Fin N)) (G : SimpleGraph (Fin N)) : Bool := by
  classical
  exact decide (e ∈ G.edgeSet)

/-- The bit on an unordered edge agrees with membership in the source graph encoding. -/
theorem edge_bit_eq_true_iff_encoding (e : Sym2 (Fin N)) (G : SimpleGraph (Fin N)) :
    edgeBit e G = true ↔ e ∈ (graphEdgeEquiv G).val := by
  classical
  simp [edgeBit, graphEdgeEquiv, SimpleGraph.mem_edgeFinset]

/-- Pauli Z on one edge of the graph register, diagonal in the computational basis. -/
noncomputable def edgePauliZ (e : Sym2 (Fin N)) :
    Matrix (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) ℂ := by
  classical
  exact Matrix.diagonal fun G => if edgeBit e G then -1 else 1

/-- Projection onto computational-basis graphs with the prescribed bit on an edge. -/
noncomputable def edgeBitProjector (bit : Bool) (e : Sym2 (Fin N)) :
    Matrix (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) ℂ := by
  classical
  exact Matrix.diagonal fun G => if edgeBit e G = bit then 1 else 0

/-- The local projectors are (I + Z)/2 for bit zero and (I - Z)/2 for bit one. -/
theorem edge_bit_projector_eq (bit : Bool) (e : Sym2 (Fin N)) :
    edgeBitProjector bit e = (1 / 2 : ℂ) •
      (1 + (if bit then (-1 : ℂ) else 1) • edgePauliZ e) := by
  classical
  ext G H
  by_cases h : G = H
  · subst H
    cases bit <;> cases hbit : edgeBit e G <;>
      norm_num [edgeBitProjector, edgePauliZ, hbit]
  · cases bit <;> simp [edgeBitProjector, edgePauliZ, h]

/-- A graph basis label passes the term if all edges of the vertex set have the prescribed bit. -/
def MatchesEdgeBits (bit : Bool) (S : Finset (Fin N)) (G : SimpleGraph (Fin N)) : Prop :=
  ∀ e ∈ edgeSupport S, edgeBit e G = bit

/-- The clique term uses bit one, and the independent-set term uses bit zero. -/
noncomputable def ramseyProjector (bit : Bool) (S : Finset (Fin N)) :
    Matrix (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) ℂ := by
  classical
  exact Matrix.diagonal fun G => if MatchesEdgeBits bit S G then 1 else 0

/-- The individual edge-bit projections commute because they are diagonal in one basis. -/
theorem edge_bit_projectors_commute (bit : Bool) (e f : Sym2 (Fin N)) :
    Commute (edgeBitProjector bit e) (edgeBitProjector bit f) := by
  classical
  simpa only [edgeBitProjector] using Matrix.commute_diagonal
    (fun G => if edgeBit e G = bit then (1 : ℂ) else 0)
    (fun G => if edgeBit f G = bit then (1 : ℂ) else 0)

/-- The term is the product of the bit projections over exactly the edges of the vertex set. -/
theorem ramsey_projector_eq_edge_product (bit : Bool) (S : Finset (Fin N)) :
    ramseyProjector bit S =
      (edgeSupport S).noncommProd (edgeBitProjector bit)
        (fun e _ f _ _ => edge_bit_projectors_commute bit e f) := by
  classical
  let coordinate (e : Sym2 (Fin N)) (G : SimpleGraph (Fin N)) : ℂ :=
    if edgeBit e G = bit then 1 else 0
  have hprod := Finset.map_noncommProd (edgeSupport S) coordinate
    (fun _ _ _ _ _ => Commute.all _ _) (Matrix.diagonalRingHom (SimpleGraph (Fin N)) ℂ)
  rw [Finset.noncommProd_eq_prod] at hprod
  calc
    ramseyProjector bit S = Matrix.diagonal (∏ e ∈ edgeSupport S, coordinate e) := by
      unfold ramseyProjector
      congr 1
      funext G
      rw [Finset.prod_apply]
      by_cases h : MatchesEdgeBits bit S G
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one (fun e he => show coordinate e G = 1 from
          ite_eq_left (h e he))).symm
      · rw [ite_eq_right h]
        change ¬ ∀ e ∈ edgeSupport S, edgeBit e G = bit at h
        obtain ⟨e, he⟩ := not_forall.mp h
        obtain ⟨hmem, hbit⟩ := not_imp.mp he
        exact (Finset.prod_eq_zero hmem (show coordinate e G = 0 from ite_eq_right hbit)).symm
    _ = _ := hprod

/-- Requiring one on every supported bit is exactly the graph's clique condition. -/
theorem matches_ones_iff_clique (S : Finset (Fin N)) (G : SimpleGraph (Fin N)) :
    MatchesEdgeBits true S G ↔ G.IsClique S := by
  classical
  rw [SimpleGraph.isClique_iff]
  constructor
  · intro h u hu v hv huv
    have hmem : s(u, v) ∈ edgeSupport S :=
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
    simpa [edgeBit, SimpleGraph.mem_edgeSet] using h _ hmem
  · intro h e he
    obtain ⟨⟨u, v⟩, hmem, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hmem
    simp [edgeBit, SimpleGraph.mem_edgeSet, h hu hv huv]

/-- Requiring zero on every supported bit is exactly the graph's independent-set condition. -/
theorem matches_zeros_iff_indep (S : Finset (Fin N)) (G : SimpleGraph (Fin N)) :
    MatchesEdgeBits false S G ↔ G.IsIndepSet S := by
  classical
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv huv
    have hmem : s(u, v) ∈ edgeSupport S :=
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
    simpa [edgeBit, SimpleGraph.mem_edgeSet] using h _ hmem
  · intro h e he
    obtain ⟨⟨u, v⟩, hmem, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hmem
    simp [edgeBit, SimpleGraph.mem_edgeSet, h hu hv huv]

/-- A Ramsey term is Hermitian and idempotent. -/
theorem ramsey_projector_is_orthogonal (bit : Bool) (S : Finset (Fin N)) :
    (ramseyProjector bit S).IsHermitian ∧
      ramseyProjector bit S * ramseyProjector bit S = ramseyProjector bit S := by
  classical
  unfold ramseyProjector
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext G
    by_cases h : MatchesEdgeBits bit S G <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext G
    by_cases h : MatchesEdgeBits bit S G <;> simp [h]

/-- One Boolean bit encodes each computational-basis matrix entry of a Ramsey term. -/
theorem ramsey_projector_entry_bit (bit : Bool) (S : Finset (Fin N))
    (G H : SimpleGraph (Fin N)) :
    ∃ entry : Bool, ramseyProjector bit S G H = if entry then 1 else 0 := by
  classical
  by_cases h : G = H
  · subst H
    exact ⟨decide (MatchesEdgeBits bit S G), by simp [ramseyProjector]⟩
  · exact ⟨false, by simp [ramseyProjector, Matrix.diagonal_apply_ne _ h]⟩

/-- Each term has Euclidean operator norm exactly one, witnessed by a complete or empty graph. -/
theorem ramsey_projector_norm_one (bit : Bool) (S : Finset (Fin N)) :
    ‖ramseyProjector bit S‖ = 1 := by
  classical
  have hmatch : ∃ G : SimpleGraph (Fin N), MatchesEdgeBits bit S G := by
    cases bit
    · refine ⟨⊥, (matches_zeros_iff_indep S ⊥).mpr ?_⟩
      simp [SimpleGraph.isIndepSet_iff, Set.Pairwise]
    · refine ⟨⊤, (matches_ones_iff_clique S ⊤).mpr ?_⟩
      simp [SimpleGraph.isClique_iff, Set.Pairwise]
  obtain ⟨G, hG⟩ := hmatch
  unfold ramseyProjector
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro H
    by_cases h : MatchesEdgeBits bit S H <;> simp [h]
  · simpa [hG] using norm_le_pi_norm
      (fun H : SimpleGraph (Fin N) => if MatchesEdgeBits bit S H then (1 : ℂ) else 0) G

end Qatlib.Papers.RamseyAdiab11.MainResults
