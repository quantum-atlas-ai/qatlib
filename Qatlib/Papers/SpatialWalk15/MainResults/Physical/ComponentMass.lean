/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LegalSizes
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindInput
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Restriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conservation of the search probability in disconnected components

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

namespace Components

open Regular

/-- Projection onto the fiber over a component label. -/
def keep {W : Type} [DecidableEq W] (π : V → W) (a : W) : Matrix V V ℂ :=
  diagonal (fun i => if π i = a then 1 else 0)

variable {W : Type} [DecidableEq W] {G : SimpleGraph V}

/-- At a vertex of the selected component the projection acts as identity. -/
theorem keep_at (π : V → W) (a : W) (x : EuclideanSpace ℂ V) (v : V) :
    op (keep π a) x v = if π v = a then x v else 0 := by
  rw [at_vertex,keep,mulVec_diagonal]
  by_cases h : π v = a <;> simp [h]

/-- The diagonal mask commutes with every matrix that has no
off-component entries. -/
theorem keep_commutes (π : V → W) (a : W) (hh : ∀ i j, π i ≠ π j → H i j = 0) :
    H*keep π a = keep π a*H := by
  ext i j
  rw [keep,mul_diagonal,diagonal_mul]
  by_cases he : π i = π j
  · rw [he,mul_comm]
  rw [hh i j he,zero_mul,mul_zero]

omit [Fintype V] [DecidableEq W] in
/-- Neither the scaled adjacency nor the marked diagonal mixes components. -/
theorem graph_split (π : V → W) (h : ∀ i j, G.Adj i j → π i = π j)
    (w : V) (γ : ℝ) (i j : V) (he : π i ≠ π j) : graphWalk G w γ i j = 0 := by
  have hn : ¬ G.Adj i j := fun hg => he (h i j hg)
  have hi : i ≠ j := fun e => he (congrArg π e)
  simp [graphWalk,mark,hi,adjMatrix_apply,hn]

/-- The amplitude at a given mark draws only on its original component. -/
theorem component_limit (π : V → W) (h : ∀ i j, G.Adj i j → π i = π j)
    (w : V) (γ t : ℝ) (x : EuclideanSpace ℂ V) :
    fromInput G w γ t x ≤ ‖op (keep π (π w)) x‖^2 := by
  let H := graphWalk G w γ
  let P := keep π (π w)
  have hh : H.IsHermitian := by
    rw [show H = graphWalk G w γ from rfl,graphWalk,← Complex.ofReal_neg]
    exact ((graph_hermitian _).smul (show IsSelfAdjoint ((-γ:ℝ):ℂ) from
      Complex.conj_ofReal _)).sub (mark_hermitian w)
  have hc : H*P = P*H := keep_commutes π (π w) (graph_split π h w γ)
  have hs (y : EuclideanSpace ℂ V) : op H (op P y) = op P (op H y) := by
    have ht := congrArg (fun M => op M y) hc
    rw [map_mul,map_mul] at ht
    exact ht
  have he := restricted_walk hs t x
  have hv := PiLp.norm_apply_le (walk H t (op P x)) w
  rw [walk_norm hh,he] at hv
  unfold P at hv
  rw [keep_at,ite_eq_left rfl] at hv
  exact pow_le_pow_left₀ (norm_nonneg _) hv _

end Components

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
