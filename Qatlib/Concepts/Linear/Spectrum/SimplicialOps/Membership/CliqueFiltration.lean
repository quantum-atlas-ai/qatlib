/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic

/-!
# Clique membership in finite filtrations

Membership queries use one unordered edge for each pair of distinct candidate
vertices. A distance threshold produces the Vietoris--Rips predicate. In the
lazy witness construction each edge can scan a supplied finite witness set;
the ledger charges its landmark distances and witness offsets.
-/

@[expose] public section

namespace Qatlib.Concepts.SimplicialOps.Membership

variable {V W : Type*} [DecidableEq V]

/-- The distinct unordered vertex pairs of a candidate simplex. -/
def edgeRequests (vertices : Finset V) : Finset (Sym2 V) :=
  vertices.offDiag.image Sym2.mk.uncurry

/-- Exactly one adjacency request is needed for each unordered pair. -/
theorem edge_requests_card (vertices : Finset V) :
    (edgeRequests vertices).card = vertices.card.choose 2 :=
  Sym2.card_image_offDiag vertices

/-- Test every requested edge and accept precisely when all answers are true. -/
def cliqueMember (adjacent : Sym2 V → Bool) (vertices : Finset V) : Bool :=
  decide (∀ edge ∈ edgeRequests vertices, adjacent edge = true)

/-- The finite edge-query predicate is the pairwise clique condition. -/
theorem clique_member_iff (adjacent : Sym2 V → Bool) (vertices : Finset V) :
    cliqueMember adjacent vertices = true ↔
      ∀ a ∈ vertices, ∀ b ∈ vertices, a ≠ b → adjacent s(a, b) = true := by
  rw [cliqueMember, decide_eq_true_eq]
  constructor
  · intro h a ha b hb hab
    exact h s(a, b) (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)
  · intro h edge he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    exact h a ha b hb hne

/-- Adding edges preserves clique membership. -/
theorem clique_member_mono {old new : Sym2 V → Bool}
    (h : ∀ edge, old edge = true → new edge = true) {vertices : Finset V}
    (hm : cliqueMember old vertices = true) : cliqueMember new vertices = true := by
  rw [cliqueMember, decide_eq_true_eq] at hm ⊢
  exact fun edge he => h edge (hm edge he)

/-- The coherent membership target keeps the vertex data and toggles the answer bit. -/
def cliqueOracle (adjacent : Sym2 V → Bool) (input : Finset V × Bool) : Finset V × Bool :=
  (input.1, Bool.xor input.2 (cliqueMember adjacent input.1))

/-- The membership toggle is reversible on the full input and answer registers. -/
theorem clique_oracle_involutive (adjacent : Sym2 V → Bool) :
    Function.Involutive (cliqueOracle adjacent) := by
  rintro ⟨vertices, bit⟩
  cases bit <;> cases h : cliqueMember adjacent vertices <;> simp [cliqueOracle, h]

/-- Compare each unordered pair's symmetric distance with the closed filtration threshold. -/
noncomputable def ripsAdjacency (distance : V → V → ℝ)
    (hs : ∀ a b, distance a b = distance b a) (threshold : ℝ) :
    Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => decide (distance a b ≤ threshold), fun a b => by
    dsimp only
    exact decide_eq_decide.mpr (by rw [hs a b])⟩

/-- The Rips predicate includes pairs at the threshold. -/
theorem rips_member_iff (distance : V → V → ℝ)
    (hs : ∀ a b, distance a b = distance b a) (threshold : ℝ) (vertices : Finset V) :
    cliqueMember (ripsAdjacency distance hs threshold) vertices = true ↔
      ∀ a ∈ vertices, ∀ b ∈ vertices, a ≠ b → distance a b ≤ threshold := by
  rw [clique_member_iff]
  simp [ripsAdjacency, Sym2.lift_mk]

/-- Increasing the Rips threshold preserves every accepted simplex. -/
theorem rips_member_mono (distance : V → V → ℝ) (hs : ∀ a b, distance a b = distance b a)
    {small large : ℝ} (h : small ≤ large) {vertices : Finset V}
    (hm : cliqueMember (ripsAdjacency distance hs small) vertices = true) :
    cliqueMember (ripsAdjacency distance hs large) vertices = true := by
  rw [rips_member_iff] at hm ⊢
  exact fun a ha b hb hne => (hm a ha b hb hne).trans h

/-- A lazy witness edge is accepted when one of the available witnesses passes the
two-distance test, with its supplied nearest-landmark offset. -/
noncomputable def witnessAdjacency [DecidableEq W] (witnesses : Finset W)
    (distance : W → V → ℝ) (offset : W → ℝ) (threshold : ℝ) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => decide
    (∃ w ∈ witnesses, max (distance w a) (distance w b) ≤ threshold + offset w),
    fun a b => by
      dsimp only
      exact decide_eq_decide.mpr (by simp only [max_comm])⟩

/-- The lazy-witness clique test requires a witness for every distinct pair.
The witnesses may vary from edge to edge. -/
theorem witness_member_iff [DecidableEq W] (witnesses : Finset W)
    (distance : W → V → ℝ) (offset : W → ℝ) (threshold : ℝ) (vertices : Finset V) :
    cliqueMember (witnessAdjacency witnesses distance offset threshold) vertices = true ↔
      ∀ a ∈ vertices, ∀ b ∈ vertices, a ≠ b →
        ∃ w ∈ witnesses, max (distance w a) (distance w b) ≤ threshold + offset w := by
  rw [clique_member_iff]
  simp [witnessAdjacency, Sym2.lift_mk]

/-- Increasing the radius preserves the lazy-witness clique condition. -/
theorem witness_member_mono [DecidableEq W] (witnesses : Finset W)
    (distance : W → V → ℝ) (offset : W → ℝ) {small large : ℝ} (h : small ≤ large)
    {vertices : Finset V}
    (hm : cliqueMember (witnessAdjacency witnesses distance offset small) vertices = true) :
    cliqueMember (witnessAdjacency witnesses distance offset large) vertices = true := by
  rw [witness_member_iff] at hm ⊢
  intro a ha b hb hne
  obtain ⟨w, hw, hdist⟩ := hm a ha b hb hne
  exact ⟨w, hw, hdist.trans (add_le_add h le_rfl)⟩

/-- An exhaustive witness plan tests every edge against every supplied witness. -/
def witnessPlan (vertices : Finset V) (witnesses : Finset W) : Finset (Sym2 V × W) :=
  edgeRequests vertices ×ˢ witnesses

/-- The direct witness scan charges two distance reads and one offset read per plan entry. -/
theorem witness_plan_read_count (vertices : Finset V) (witnesses : Finset W) :
    3 * (witnessPlan vertices witnesses).card = 3 * vertices.card.choose 2 * witnesses.card := by
  rw [witnessPlan, Finset.card_product, edge_requests_card, Nat.mul_assoc]

end Qatlib.Concepts.SimplicialOps.Membership
