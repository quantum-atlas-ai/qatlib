/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CentralSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading entries of the full compression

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

/-- Count of directed edges in the induced graph on the complement.
Each undirected internal edge contributes in both directions. -/
def internalCount (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ, G.adjMatrix ℝ i j

/-- The query sites give direct access to matrix entries. -/
theorem read_site (H : Matrix V V ℂ) (i j : V) :
    ⟪ket i,op H (ket j)⟫_ℂ = H i j := by rw [read_ket,apply_column]

/-- A compressed off-diagonal entry is a normalized row sum. -/
theorem read_outside (H : Matrix V V ℂ) (i : V) (D : Finset V) :
    ⟪ket i,op H (outside D)⟫_ℂ = (ρ Dᶜ.card:ℂ) * ∑ j ∈ Dᶜ, H i j := by
  rw [outside,fieldState,map_smul,map_sum,inner_smul_right,inner_sum]
  simp_rw [read_site]

/-- The opposite entry agrees whenever the entry is real and the
operator is Hermitian. -/
theorem reflect_real (hh : H.IsHermitian) (h : ⟪x,op H y⟫_ℂ = (a:ℂ)) :
    ⟪y,op H x⟫_ℂ = (a:ℂ) := by
  rw [← test_hermitian hh,← inner_conj_symm,h,Complex.conj_ofReal]

/-- Finite graph identity for the central diagonal, valid with arbitrary
changes on the deleted rows and columns. -/
theorem central_diagonal (he : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ,
    H i j = -((d⁻¹:ℝ):ℂ) * (G.adjMatrix ℝ i j:ℂ)) :
    ⟪outside D,op H (outside D)⟫_ℂ =
      ((-d⁻¹ * internalCount G D / Dᶜ.card:ℝ):ℂ) := by
  rw [outside,fieldState,map_smul,map_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    sum_inner]
  have ht : ∑ i ∈ Dᶜ, ⟪ket i,∑ j ∈ Dᶜ, op H (ket j)⟫_ℂ =
      -((d⁻¹:ℝ):ℂ) * (internalCount G D:ℂ) := by
    rw [internalCount,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [read_site,he i hi j hj]
  rw [ht,← mul_assoc,← sq,← Complex.ofReal_pow,rho_sq]
  push_cast
  ring

/-- If every neighbor is retained, the row sum uses the whole
degree, even when the marked vertices have unequal degrees. -/
theorem central_row (he : ∀ j ∈ D, ¬ G.Adj i j)
    (hr : ∀ j ∈ Dᶜ, H i j = (a:ℂ) * (G.adjMatrix ℝ i j:ℂ)) :
    ⟪ket i,op H (outside D)⟫_ℂ = ((ρ Dᶜ.card * a * valence G i:ℝ):ℂ) := by
  have ha : ∑ j ∈ Dᶜ, G.adjMatrix ℝ i j = valence G i := by
    rw [← adjacency_row]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp [SimpleGraph.adjMatrix_apply,he j (by simpa using hj)]
  rw [read_outside,← ha,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,Complex.ofReal_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl hr

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
