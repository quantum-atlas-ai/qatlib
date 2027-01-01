/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.UnresolvedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding the second search level and the lowest residual level

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Second level with multiplicity of an actual Hermitian matrix,
witnessed by a complete orthonormal eigenbasis. -/
def SecondEnergy (H : Matrix V V ℂ) (d : ℝ) :=
  ∃ (e : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (E : V → ℝ) (i j : V),
    (∀ k, op H (e k) = (E k:ℂ) • e k) ∧ i ≠ j ∧ E i ≤ E j ∧
    E j = d ∧ ∀ k, k ≠ i → E j ≤ E k

/-- Second energy of a possibly unresolved doublet. -/
theorem Doublet.second (h : Doublet H η) :
    ∃ d, SecondEnergy H d ∧ |d+1| ≤ 2*η := by
  obtain ⟨e,E,i,j,hb,hij,he,_,hd,ht⟩ := h
  refine ⟨E j,⟨e,E,i,j,hb,hij,he,rfl,?_⟩,hd⟩
  intro k hk
  by_cases hu : k = j
  · exact hu ▸ le_rfl
  linarith [(ht k hk hu).1]

/-- Ground energy with the sign appropriate for the negative walk. -/
def BottomEnergy (H : Matrix V V ℂ) (d : ℝ) :=
  ∃ v : EuclideanSpace ℂ V, ‖v‖ = 1 ∧ op H v = (d:ℂ) • v ∧
    ∀ (b : ℝ) (x : EuclideanSpace ℂ V), ‖x‖ = 1 → op H x = (b:ℂ) • x → d ≤ b

/-- Negating a principal eigenpair gives a lowest level. -/
theorem Principal.bottom (h : Principal H v a) : BottomEnergy (-H) (-a) := by
  refine ⟨v,h.2.1,?_,?_⟩
  · rw [map_neg,_root_.neg_apply,h.2.2.1,Complex.ofReal_neg,neg_smul]
  intro b x hx he
  have hu : op H x = ((-b:ℝ):ℂ) • x := by
    rw [map_neg,_root_.neg_apply] at he
    rw [Complex.ofReal_neg,neg_smul,← he,neg_neg]
  linarith [h.2.2.2 _ x hx hu]

/-- All eigenvalues of the primed term are small, so in particular
the bottom level of its negative is close to zero. -/
theorem Aligned.cut_bottom [Nonempty V] (h : Aligned H s v a t b) :
    ∃ d, BottomEnergy (-(cutTop H v a)) d ∧ |d| ≤ 10*b := by
  obtain ⟨i,hi⟩ := highest (cut_hermitian h.1.1 v a)
  refine ⟨_,hi.bottom,?_⟩
  have hu := h.cut ((cut_hermitian h.1.1 v a).eigenvectorBasis i)
  rw [hi.2.2.1,scale_norm,hi.2.1,mul_one,mul_one] at hu
  rwa [abs_neg]

/-- Identity with the required distribution of signs in equations
1 and 51, after shifting the common energy to zero. -/
theorem shifted_graph (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (i : V) :
    shifted (graphWalk G i (1/d)) (-1) =
      pairFrame (remainder (scaledGraph G d) (initial V)) (initial V) (ket i) := by
  rw [pairFrame,remainder,target_ket,shifted,graphWalk,one_div,neg_smul,scaledGraph,
    Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
  abel

/-- Uniform control of the full search doublet from a near-projector
estimate on the scaled adjacency. -/
theorem search_doublet (h : NearProjector (scaledGraph G d) (initial V) b)
    (hi : ρ (Fintype.card V)+b ≤ 1/64) (i : V) :
    Doublet (graphWalk G i (1/d)) (ρ (Fintype.card V)+b) := by
  have : Nonempty V := ⟨i⟩
  refine doublet_of_shift (shifted_graph G d i)
    (h.1.sub (target_hermitian _)) h.2.1 (ket_norm i) ?_ h.remainder_bound hi
  rw [read_ket,initial_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos Fintype.card_pos)]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
