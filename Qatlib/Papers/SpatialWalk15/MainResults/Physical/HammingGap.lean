/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PreferredBasis
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PlaneSpectrum
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual normalized adjacency gap of the Hamming family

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
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- The unscaled nonprincipal adjacency bound with the exact degree.
This controls both positive and negative levels. -/
theorem off_bound (hq : 3 ≤ q) {x : EuclideanSpace ℂ (Word q)} (hx : x ≠ 0)
    (ho : ⟪initial (Word q),x⟫_ℂ = 0)
    (he : op ((graph q).adjMatrix ℂ) x = (a:ℂ) • x) :
    |a| ≤ 2/3*(valency q:ℝ) := by
  have hn : 0 < Fintype.card (Word q) := by rw [order]; exact pow_pos (by omega) _
  have hx' : x.ofLp ≠ 0 := fun h => hx (by ext1 i; exact congrFun h i)
  have ha : (graph q).adjMatrix ℂ *ᵥ x.ofLp = (a:ℂ) • x.ofLp := by
    funext i
    rw [← at_vertex,he]
    rfl
  have ht := off_levels hx' (Orbit.zero_sum hn ho) ha
  have hl : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [valency,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,Nat.cast_ofNat,abs_le]
  rcases ht with h|h|h <;> constructor <;> linarith

/-- Positive degree for the range used in the example. -/
theorem valency_pos (hq : 3 ≤ q) : 0 < valency q := by unfold valency; omega

/-- A full simultaneous diagonalization, including the phases required
by the definition of the regular search test. -/
theorem system (hq : 3 ≤ q) :
    ∃ (e : OrthonormalBasis (Word q) ℂ (EuclideanSpace ℂ (Word q)))
      (i : Word q) (E : Word q → ℝ), e i = initial (Word q) ∧
      (∀ j, op ((graph q).adjMatrix ℂ) (e j) = (E j:ℂ) • e j) ∧
      E i = valency q ∧ ∀ j, j ≠ i → |E j/(valency q:ℝ)| ≤ 2/3 := by
  have hn : 0 < Fintype.card (Word q) := by rw [order]; exact pow_pos (by omega) _
  have ht : op ((graph q).adjMatrix ℂ) (initial (Word q)) =
      ((valency q:ℝ):ℂ) • initial (Word q) := by
    rw [Complex.ofReal_natCast,regular_top (regular q)]
  have hk : (0:ℝ) < valency q := by exact_mod_cast valency_pos hq
  have hu (x) (ho : ⟪initial (Word q),x⟫_ℂ = 0)
      (hx : op ((graph q).adjMatrix ℂ) x = ((valency q:ℝ):ℂ) • x) : x = 0 := by
    by_contra h
    linarith [off_bound hq h ho hx,le_abs_self (valency q:ℝ)]
  obtain ⟨e,i,E,hi,hv,he⟩ := preferred_basis (graph_hermitian _) (initial_norm hn) ht hu
  refine ⟨e,i,E,hi,hv,he,?_⟩
  intro j hj
  have ho : ⟪initial (Word q),e j⟫_ℂ = 0 := by
    rw [← hi]
    exact e.orthonormal.2 hj.symm
  rw [abs_div,abs_of_pos hk,div_le_iff₀ hk]
  exact off_bound hq (e.orthonormal.ne_zero j) ho (hv j)

/-- The positive regular-graph hypothesis in the main text. -/
theorem connected (hq : 3 ≤ q) : ConnectedBand (graph q) (valency q) (2/3) := by
  obtain ⟨e,i,E,hi,hv,he,hb⟩ := system hq
  exact ⟨regular _,valency_pos hq,e,i,E,hi,hv,he,
    fun j hj => (le_abs_self _).trans (hb j hj)⟩

/-- In fact the stronger two-sided gap of Lemma 1 holds directly. -/
theorem gap (hq : 3 ≤ q) :
    Gap (scaledGraph (graph q) (valency q)) (initial (Word q)) (2/3) := by
  obtain ⟨e,i,E,hi,hv,he,hb⟩ := system hq
  have hk := valency_pos hq
  rw [← hi]
  exact spectral_gap e i (fun j => E j/(valency q:ℝ)) (scaled_hermitian _ _)
    (fun j => normalize_level _ (hv j) _) (by rw [he,div_self (by positivity)])
    (by norm_num) (by norm_num) hb

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
