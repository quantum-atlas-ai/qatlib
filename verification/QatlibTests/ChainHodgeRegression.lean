/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SimplicialMath.ChainHodge.PersistentNullity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Ordinary and persistent harmonic representatives

The ordinary example has two nonzero consecutive boundaries and a surviving third
coordinate. The persistent example is an inclusion of three isolated vertices into
a graph containing a two-edge path through a new fourth vertex. The sum of the two
edges enters the restricted domain, and the isolated vertex survives in homology.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped RealInnerProductSpace
open Qatlib.Foundations.SimplicialMath.ChainHodge

namespace QatlibTests.ChainHodgeRegression

noncomputable section

private abbrev Triple := WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))

/-- The ordinary outgoing map reads the first coordinate. -/
private def ordinaryDown : Triple →ₗ[ℝ] ℝ :=
  WithLp.fstₗ 2 ℝ ℝ (WithLp 2 (ℝ × ℝ))

/-- The ordinary incoming map has image the second coordinate. -/
private def ordinaryUp : ℝ →ₗ[ℝ] Triple :=
  LinearMap.toSpanSingleton ℝ Triple (.toLp 2 (0, .toLp 2 (1, 0)))

/-- Both ordinary boundary maps are nonzero, and their composite vanishes. -/
private theorem ordinary_chain :
    ordinaryDown ≠ 0 ∧ ordinaryUp ≠ 0 ∧ ordinaryDown.comp ordinaryUp = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := LinearMap.congr_fun h (.toLp 2 (1, .toLp 2 (0, 0)))
    change (1 : ℝ) = 0 at he
    exact one_ne_zero he
  · intro h
    have he := congrArg (fun x : Triple ↦ x.snd.fst) (LinearMap.congr_fun h 1)
    norm_num [ordinaryUp, LinearMap.toSpanSingleton_apply_one] at he
  · apply LinearMap.ext
    intro x
    change x * 0 = 0
    exact mul_zero x

/-- The nonzero third coordinate has a nonzero homology class via the Hodge equivalence. -/
example : ∃ c : ordinaryDown.ker ⧸ cycleBoundaries ordinaryDown ordinaryUp,
    homologyEquivHarmonic ordinaryDown ordinaryUp ordinary_chain.2.2 c ≠ 0 := by
  let x : Triple := .toLp 2 (0, .toLp 2 (0, 1))
  have hx : x ∈ (chainLaplacian ordinaryDown ordinaryUp).ker := by
    rw [ker_chainLaplacian]
    refine ⟨rfl, (ordinaryUp.range.mem_orthogonal x).2 ?_⟩
    rintro _ ⟨a, rfl⟩
    simp [x, ordinaryUp, LinearMap.toSpanSingleton, inner_smul_left]
  let e := homologyEquivHarmonic ordinaryDown ordinaryUp ordinary_chain.2.2
  refine ⟨e.symm ⟨x, hx⟩, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  intro h
  have he := congrArg (fun z : (chainLaplacian ordinaryDown ordinaryUp).ker ↦ z.val.snd.snd) h
  exact one_ne_zero he

private abbrev Edges := EuclideanSpace ℝ (Fin 2)
private abbrev Vertices := EuclideanSpace ℝ (Fin 4)

/-- The oriented edges run from vertex zero to vertex three and from three to one. -/
private def graphUp : Edges →ₗ[ℝ] Vertices :=
  Matrix.toLpLin 2 2 !![-1, 0; 0, 1; 0, 0; 1, -1]

/-- In ordinary degree-zero homology the outgoing boundary is zero. -/
private def graphDown : Vertices →ₗ[ℝ] ℝ := 0

/-- The earlier graph has vertices zero, one and two, and no edges. -/
private def earlierGraph : ChainSegmentSubcomplex graphDown graphUp where
  upper := ⊥
  middle := (EuclideanSpace.projₗ 3).ker
  lower := ⊥
  map_down := by intro x _; simp [graphDown]
  map_up := by intro x hx; simp [(Submodule.mem_bot ℝ).mp hx]

/-- The last two coordinates record the isolated vertex and the outside vertex. -/
private theorem graphUp_coordinates (c : Edges) :
    graphUp c 2 = 0 ∧ graphUp c 3 = c 0 - c 1 := by
  simp [graphUp, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Neither individual edge has its boundary in the earlier space, but their sum does. -/
example : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∉ earlierGraph.restrictedDomain ∧
    WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) ∉ earlierGraph.restrictedDomain ∧
    WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) ∈ earlierGraph.restrictedDomain := by
  change graphUp (WithLp.toLp 2 ![1, 0]) 3 ≠ 0 ∧
    graphUp (WithLp.toLp 2 ![0, 1]) 3 ≠ 0 ∧ graphUp (WithLp.toLp 2 ![1, 1]) 3 = 0
  norm_num [graphUp_coordinates]

/-- The graph boundaries satisfy the chain condition in degree zero. -/
private theorem graph_chain : graphDown.comp graphUp = 0 := by
  simp [graphDown]

/-- The sum of the two oriented edges fills a nonzero earlier homology class. -/
example : ∃ c, c ≠ 0 ∧ earlierGraph.homologyMap c = 0 := by
  let p : Edges := .toLp 2 ![1, 1]
  have hp : p ∈ earlierGraph.restrictedDomain := by
    change graphUp p 3 = 0
    rw [(graphUp_coordinates p).2]
    exact sub_self (1 : ℝ)
  let v : earlierGraph.middle := earlierGraph.restrictedUp ⟨p, hp⟩
  let z : earlierGraph.down.ker := ⟨v, Subtype.ext rfl⟩
  let c := (cycleBoundaries earlierGraph.down earlierGraph.up).mkQ z
  refine ⟨c, ?_, ?_⟩
  · intro hc
    change Submodule.Quotient.mk z = 0 at hc
    rw [Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨a, ha⟩ := hc
    have ha0 : a = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp a.property)
    rw [ha0, map_zero] at ha
    have he := congrArg (fun y : earlierGraph.middle ↦ (y : Vertices) 0) ha
    norm_num [z, v, ChainSegmentSubcomplex.restrictedUp, p, graphUp, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at he
  · change Submodule.Quotient.mk (earlierGraph.includeCycles z) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨p, rfl⟩

/-- The isolated earlier vertex maps to a nonzero class in later homology. -/
private theorem graph_homology_image_nonzero :
    ∃ x : earlierGraph.homologyMap.range, x ≠ 0 := by
  let v : Vertices := .toLp 2 ![0, 0, 1, 0]
  let z : earlierGraph.down.ker := ⟨⟨v, rfl⟩, Subtype.ext rfl⟩
  let c := (cycleBoundaries earlierGraph.down earlierGraph.up).mkQ z
  refine ⟨⟨earlierGraph.homologyMap c, ⟨c, rfl⟩⟩, ?_⟩
  intro h
  have hz := congrArg Subtype.val h
  change Submodule.Quotient.mk (earlierGraph.includeCycles z) = 0 at hz
  rw [Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨a, ha⟩ := hz
  have h₂ := congrArg (fun y : Vertices ↦ y 2) ha
  exact zero_ne_one ((graphUp_coordinates a).1.symm.trans h₂)

/-- Both sides of persistent nullity have positive dimension for the graph inclusion. -/
example : 0 < Module.finrank ℝ earlierGraph.homologyMap.range ∧
    Module.finrank ℝ earlierGraph.homologyMap.range =
      Module.finrank ℝ earlierGraph.persistentLaplacian.ker := by
  obtain ⟨x, hx⟩ := graph_homology_image_nonzero
  have : Nontrivial earlierGraph.homologyMap.range := ⟨⟨x, 0, hx⟩⟩
  exact ⟨Module.finrank_pos, earlierGraph.finrank_persistentHomology_eq_nullity graph_chain⟩

end

end QatlibTests.ChainHodgeRegression
