/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BallSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A change of measure under deletion of a known edge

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
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}


omit [Fintype V] [DecidableEq V] in
/-- Deleting one specified edge is injective on graphs that contain it. -/
theorem erase_injective (hG : G.Adj v w) (hA : A.Adj v w)
    (h : erase G v w = erase A v w) : G = A := by
  apply edgeSet_injective
  have he := congrArg edgeSet h
  simp only [erase,edgeSet_deleteEdges] at he
  ext e
  by_cases hu : e = s(v,w)
  · subst e
    simp [hG,hA]
  simpa [hu] using Set.ext_iff.mp he e

/-- Exact multiplication rule for the independent edge probabilities,
including both boundary parameters. -/
theorem erase_mass (p : unitInterval) (he : G.Adj v w) :
    (1-(p:ℝ))*atom p G = (p:ℝ)*atom p (erase G v w) := by
  let e : EdgeIndex V := ⟨s(v,w),by simpa using he.ne⟩
  have h₁ : bits G e = true := by simpa [bits,e] using he
  have h₂ : bits (erase G v w) e = false := by simp [bits,e,erase]
  have h₃ : ∏ f ∈ Finset.univ.erase e, weight p (bits G f) =
      ∏ f ∈ Finset.univ.erase e, weight p (bits (erase G v w) f) := by
    refine Finset.prod_congr rfl fun f hf => ?_
    have hn : f.val ≠ s(v,w) := fun h => (Finset.mem_erase.mp hf).1 (Subtype.ext h)
    simp [bits,erase,hn]
  rw [atom_product,atom_product,
    ← Finset.mul_prod_erase Finset.univ (fun f => weight p (bits G f)) (Finset.mem_univ e),
    ← Finset.mul_prod_erase Finset.univ (fun f => weight p (bits (erase G v w) f))
      (Finset.mem_univ e),h₁,h₂,h₃]
  simp [weight,mul_left_comm]

/-- Transfer a probability estimate through edge deletion. The event
on the right can depend on the entire graph after this deletion. -/
theorem erase_probability (p : unitInterval) (v w : V) (S D : Set (SimpleGraph V))
    (h : ∀ G ∈ S, G.Adj v w ∧ erase G v w ∈ D) :
    (1-(p:ℝ))*chance p S ≤ (p:ℝ)*chance p D := by
  let F := Finset.univ.filter (fun G => G ∈ S)
  let J := Finset.univ.filter (fun G => G ∈ D)
  let g := fun G => erase G v w
  have hi : Set.InjOn g ↑F := by
    intro G hG A hA he
    exact erase_injective (h G (Finset.mem_filter.mp hG).2).1
      (h A (Finset.mem_filter.mp hA).2).1 he
  have hs : F.image g ⊆ J := by
    intro A hA
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h G (Finset.mem_filter.mp hG).2).2⟩
  rw [chance_sum,chance_sum,Finset.mul_sum]
  have hm : ∑ G ∈ F, (1-(p:ℝ))*atom p G = (p:ℝ)*∑ A ∈ F.image g, atom p A := by
    rw [Finset.sum_image hi,Finset.mul_sum]
    exact Finset.sum_congr rfl fun G hG => erase_mass p (h G (Finset.mem_filter.mp hG).2).1
  exact hm.le.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => atom_nonneg _ _)) p.2.1)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
