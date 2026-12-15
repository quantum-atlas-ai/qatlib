/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.LogicalOps.QuotientWeight
public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.CssBuild.Classical
public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.ErrorClasses.Quotient

@[expose] public section

/-!
# CSS logical spaces and qubit permutations

The syndrome kernel uses the two public CSS check matrices. Their orthogonality
puts both stabilizer row spaces inside the kernel. The least weight over the
nonzero quotient classes recovers the public CSS distance, and simultaneous
column permutations preserve all logical class weights. The construction concerns
binary Pauli labels and does not require full row rank.
-/

namespace Qatlib.Concepts.ErrorCorrection.LogicalOps

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.ErrorCorrection.ErrorClasses
open scoped Matrix

variable {ι κX κZ : Type*} [Fintype ι] [Fintype κX] [Fintype κZ]

/-- The CSS syndrome as a linear map on binary Pauli labels. -/
def cssSyndromeLinear (c : CssData ι κX κZ) :
    PauliLabel ι →ₗ[ZMod 2] (κX → ZMod 2) × (κZ → ZMod 2) :=
  (c.hX.mulVecLin.comp (LinearMap.snd ..)).prod
    (c.hZ.mulVecLin.comp (LinearMap.fst ..))

/-- The Pauli labels with zero syndrome against all CSS checks. -/
def cssUndetectable (c : CssData ι κX κZ) : Submodule (ZMod 2) (PauliLabel ι) :=
  LinearMap.ker (cssSyndromeLinear c)

omit [Fintype κX] [Fintype κZ] in
/-- A label lies in the CSS syndrome kernel exactly when its public syndrome is zero. -/
theorem mem_css_undetectable (c : CssData ι κX κZ) (v : PauliLabel ι) :
    v ∈ cssUndetectable c ↔ pauliSyndrome c v = 0 :=
  Iff.rfl

/-- Orthogonality of the two check matrices makes all stabilizer labels undetectable. -/
theorem stabilizer_space_le_css_undetectable (c : CssData ι κX κZ) :
    stabilizerSpace c ≤ cssUndetectable c := by
  rintro v ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hZX : c.hZ * c.hXᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose c.hcompat
  apply (mem_css_undetectable c v).mpr
  change (c.hX *ᵥ v.2, c.hZ *ᵥ v.1) = (0, 0)
  change c.hXᵀ *ᵥ a = v.1 at ha
  change c.hZᵀ *ᵥ b = v.2 at hb
  rw [← ha, ← hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, c.hcompat, hZX,
    Matrix.zero_mulVec, Matrix.zero_mulVec]

/-- The CSS logical Pauli space, the syndrome kernel modulo the two stabilizer row spaces. -/
abbrev CssLogicalSpace (c : CssData ι κX κZ) :=
  LogicalSpace (cssUndetectable c) (stabilizerSpace c)

/-- Minimizing over nonzero CSS logical classes recovers the public CSS distance. -/
theorem logical_distance_eq_css_distance (c : CssData ι κX κZ) :
    logicalDistance (cssUndetectable c) (stabilizerSpace c) = cssDistance c := by
  rw [logical_distance_eq_sInf, cssDistance_eq_logical]
  congr 1
  ext w
  constructor
  · rintro ⟨⟨x, z⟩, hk, hs, rfl⟩
    have h := (mem_css_undetectable c (x, z)).mp hk
    exact ⟨x, z, congrArg Prod.fst h, congrArg Prod.snd h, hs, rfl⟩
  · rintro ⟨x, z, hx, hz, hs, rfl⟩
    exact ⟨(x, z), (mem_css_undetectable c _).mpr (Prod.ext hx hz), hs, rfl⟩

/-- A simultaneous permutation of a check matrix's columns and its input leaves its output fixed. -/
private theorem check_reindex {κ : Type*} (H : Matrix κ ι (ZMod 2))
    (p : Equiv.Perm ι) (x : ι → ZMod 2) :
    H.submatrix (Equiv.refl κ) p *ᵥ (x ∘ p) = H *ᵥ x := by
  funext i
  exact Equiv.sum_comp p (fun j => H i j * x j)

omit [Fintype κX] [Fintype κZ] in
/-- Simultaneously reindexing check columns and label coordinates preserves the syndrome. -/
theorem css_syndrome_reindex (c : CssData ι κX κZ) (p : Equiv.Perm ι) (v : PauliLabel ι) :
    pauliSyndrome (reindexCss c p) (reindexLabel p v) = pauliSyndrome c v :=
  Prod.ext (check_reindex c.hX p v.2) (check_reindex c.hZ p v.1)

omit [Fintype ι] in
/-- A column permutation carries linear combinations of rows to the corresponding combinations. -/
private theorem row_range_reindex {κ : Type*} [Fintype κ] (H : Matrix κ ι (ZMod 2))
    (p : Equiv.Perm ι) (x : ι → ZMod 2) :
    x ∘ p ∈ LinearMap.range (H.submatrix (Equiv.refl κ) p)ᵀ.mulVecLin ↔
      x ∈ LinearMap.range Hᵀ.mulVecLin := by
  change (∃ a, (Hᵀ *ᵥ a) ∘ p = x ∘ p) ↔ ∃ a, Hᵀ *ᵥ a = x
  exact exists_congr fun a => ⟨fun h => by
    funext i
    simpa using congrFun h (p.symm i), congrArg (· ∘ p)⟩

omit [Fintype κX] [Fintype κZ] in
/-- The coordinate permutation transports the syndrome kernel onto the reindexed kernel. -/
theorem css_kernel_reindex (c : CssData ι κX κZ) (p : Equiv.Perm ι) :
    (cssUndetectable c).map (reindexLabel p).toLinearMap =
      cssUndetectable (reindexCss c p) := by
  ext v
  obtain ⟨x, rfl⟩ := (reindexLabel p).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_css_undetectable,
    mem_css_undetectable, css_syndrome_reindex]

/-- The same permutation transports the product of the two stabilizer row spaces. -/
theorem css_stabilizers_reindex (c : CssData ι κX κZ) (p : Equiv.Perm ι) :
    (stabilizerSpace c).map (reindexLabel p).toLinearMap =
      stabilizerSpace (reindexCss c p) := by
  ext v
  obtain ⟨x, rfl⟩ := (reindexLabel p).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact (and_congr (row_range_reindex c.hX p x.1) (row_range_reindex c.hZ p x.2)).symm

/-- Simultaneously permuting the CSS check columns induces a linear equivalence on logical classes. -/
noncomputable def reindexCssLogical (c : CssData ι κX κZ) (p : Equiv.Perm ι) :
    CssLogicalSpace c ≃ₗ[ZMod 2] CssLogicalSpace (reindexCss c p) :=
  reindexLogical p (css_kernel_reindex c p) (css_stabilizers_reindex c p)

/-- The reindexed logical class has the same minimum physical support weight. -/
theorem css_logical_weight_reindex (c : CssData ι κX κZ) (p : Equiv.Perm ι)
    (q : CssLogicalSpace c) : logicalWeight (reindexCssLogical c p q) = logicalWeight q :=
  logical_weight_reindex p (css_kernel_reindex c p) (css_stabilizers_reindex c p) q

/-- The public CSS distance is invariant under simultaneous column permutations. -/
theorem css_distance_reindex (c : CssData ι κX κZ) (p : Equiv.Perm ι) :
    cssDistance (reindexCss c p) = cssDistance c := by
  rw [← logical_distance_eq_css_distance, ← logical_distance_eq_css_distance]
  exact logical_distance_reindex p (css_kernel_reindex c p) (css_stabilizers_reindex c p)

end Qatlib.Concepts.ErrorCorrection.LogicalOps
