/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Coarea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directed energy identities for regular adjacency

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {f g y₀ : V → ℝ}


omit [DecidableEq V] in
/-- Both orientations of every edge occur once in the full sum. -/
theorem reverse_sum (G : SimpleGraph V) (f : V → V → ℝ) :
    ∑ p ∈ arrows G Finset.univ Finset.univ, f p.1 p.2 =
      ∑ p ∈ arrows G Finset.univ Finset.univ, f p.2 p.1 := by
  refine Finset.sum_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ he => Prod.swap_injective he)
    ?_ (fun _ _ => rfl)
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv,ha⟩ := mem_arrows.mp h
    exact mem_arrows.mpr ⟨hv,hu,ha.symm⟩
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv,ha⟩ := mem_arrows.mp h
  exact ⟨(v,u),mem_arrows.mpr ⟨hv,hu,ha.symm⟩,rfl⟩

omit [DecidableEq V] in
/-- Each vertex occurs as a first endpoint exactly k times. -/
theorem repeat_source (hg : UniformDegree G k) (f : V → ℝ) :
    ∑ p ∈ arrows G Finset.univ Finset.univ, f p.1 = k*∑ i, f i := by
  have hd (i : V) : (G.neighborFinset i).card = k := by
    rw [card_neighborFinset_eq_degree,(uniform_iff G k).mp hg i]
  rw [sum_arrows G Finset.univ (fun i _ => f i),Finset.mul_sum]
  simp only [Finset.sum_const,nsmul_eq_mul,hd]

omit [DecidableEq V] in
/-- The second factor in the squared coarea bound. -/
theorem together_bound (hg : UniformDegree G k) (f : V → ℝ) :
    together G f ≤ 4*k*∑ i, f i^2 := by
  have he (p : V × V) : (f p.1+f p.2)^2 ≤ 2*f p.1^2+2*f p.2^2 := by
    linarith [sq_nonneg (f p.1-f p.2)]
  refine (Finset.sum_le_sum fun p _ => he p).trans_eq ?_
  rw [Finset.sum_add_distrib,← reverse_sum G (fun i _ => 2*f i^2),
    repeat_source hg (fun i => 2*f i^2),← Finset.mul_sum]
  ring

/-- Real adjacency eigenfunction equation in neighbor-sum form. -/
def Level (G : SimpleGraph V) (f : V → ℝ) (a : ℝ) :=
  ∀ i, ∑ j ∈ G.neighborFinset i, f j = a*f i

omit [DecidableEq V] in
/-- A mixed directed sum evaluated using the eigenvalue equation. -/
theorem Level.mixed (he : Level G f a) (g : V → ℝ) :
    ∑ p ∈ arrows G Finset.univ Finset.univ, g p.1*f p.2 =
      a*∑ i, g i*f i := by
  rw [sum_arrows G Finset.univ (fun i j => g i*f j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,he i]
  ring

omit [DecidableEq V] in
/-- Bilinear Dirichlet identity for the two orientations together. -/
theorem Level.dirichlet (he : Level G f a) (hg : UniformDegree G k) (g : V → ℝ) :
    ∑ p ∈ arrows G Finset.univ Finset.univ, (g p.1-g p.2)*(f p.1-f p.2) =
      2*((k:ℝ)-a)*∑ i, g i*f i := by
  have hu (p : V × V) : (g p.1-g p.2)*(f p.1-f p.2) =
      (g p.1*f p.1-g p.1*f p.2)+(g p.2*f p.2-g p.2*f p.1) := by ring
  simp_rw [hu]
  rw [Finset.sum_add_distrib,← reverse_sum G (fun i j => g i*f i-g i*f j),
    Finset.sum_sub_distrib,repeat_source hg (fun i => g i*f i),he.mixed]
  ring

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
