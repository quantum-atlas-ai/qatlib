/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.KhovanovHom25.MainResults.Section8.GraphSpectrum
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The subset upper bound for the Khovanov signless Laplacian

For arXiv:2501.12378v2, Section 8.1 and Theorem 24, use a two-color sign
inside the selected vertices and zero outside. On the paper's actual
particle-sector matrix this yields the cut weight, twice the loop weight,
and four times the monochromatic off-diagonal weight. The resulting bound
uses the attained repair minimum on any nonempty subset of the sector.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Papers.KhovanovHom25

open Qatlib.Papers.KhovanovHom25.MainResults

noncomputable section

private def subsetSign {ℓ : ℕ} (S : Finset (Vertex ℓ)) (c : Vertex ℓ → Bool) (v : Vertex ℓ) : ℝ :=
  if v ∈ S then SectorKernel.sign c v else 0

private theorem subsetSign_sq {ℓ : ℕ} (S : Finset (Vertex ℓ)) (c : Vertex ℓ → Bool) (v : Vertex ℓ) :
    subsetSign S c v ^ 2 = if v ∈ S then 1 else 0 := by
  by_cases hv : v ∈ S <;> simp [subsetSign, hv, WeightedForm.sign_sq]

private theorem sum_on_subset {ℓ k : ℕ} (S : Finset (Vertex ℓ)) (hS : S ⊆ vertexSet ℓ k)
    (f : Vertex ℓ → ℝ) :
    (∑ v : GraphSpectrum.Sector ℓ k, if v.val ∈ S then f v.val else 0) = ∑ v ∈ S, f v := by
  rw [GraphSpectrum.sum_sector (fun v => if v ∈ S then f v else 0), ← Finset.sum_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hv => ⟨hS hv, hv⟩⟩

private theorem cut_on_sector {ℓ k p : ℕ} (m : Fin p → Fin ℓ × Fin ℓ)
    (S : Finset (Vertex ℓ)) (hS : S ⊆ vertexSet ℓ k) :
    (∑ v : GraphSpectrum.Sector ℓ k, ∑ u : GraphSpectrum.Sector ℓ k,
      if v.val ∈ S ∧ u.val ∉ S then (edgeWeightAt p m v.val u.val : ℝ) else 0) =
      (cutWeight p m S : ℝ) := by
  rw [GraphSpectrum.sum_sector₂ (fun v u =>
    if v ∈ S ∧ u ∉ S then (edgeWeightAt p m v u : ℝ) else 0), cutWeight]
  push_cast [apply_ite]
  have hrow (v : Vertex ℓ) : (∑ u ∈ vertexSet ℓ k,
      if v ∈ S ∧ u ∉ S then (edgeWeightAt p m v u : ℝ) else 0) =
      if v ∈ S then ∑ u ∈ Finset.univ \ S, (edgeWeightAt p m v u : ℝ) else 0 := by
    by_cases hv : v ∈ S
    · simp only [hv, true_and, ite_true]
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro u hu
        simp only [Finset.mem_filter] at hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu.2⟩
      · intro u hu hnot
        have hOut : u ∉ vertexSet ℓ k := fun hu' =>
          hnot (Finset.mem_filter.mpr ⟨hu', (Finset.mem_sdiff.mp hu).2⟩)
        rw [GraphEdges.weight_outside k p m (hS hv) hOut, Nat.cast_zero]
    · simp [hv]
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hv => ⟨hS hv, hv⟩⟩

private theorem same_color_on_subset {ℓ k p : ℕ} (m : Fin p → Fin ℓ × Fin ℓ)
    (S : Finset (Vertex ℓ)) (hS : S ⊆ vertexSet ℓ k) (c : Vertex ℓ → Bool) :
    (∑ v : GraphSpectrum.Sector ℓ k, ∑ u : GraphSpectrum.Sector ℓ k,
      if v.val ∈ S ∧ u.val ∈ S ∧ c v.val = c u.val then (edgeWeightAt p m v.val u.val : ℝ) else 0)
      = 2 * (RepairModel.edgeCost p m S c : ℝ) := by
  unfold RepairModel.edgeCost
  push_cast [apply_ite]
  rw [show (2 : ℝ) * (1 / 2 * (∑ v ∈ S, ∑ u ∈ S,
      if c v = c u then (edgeWeightAt p m v u : ℝ) else 0)) =
      ∑ v ∈ S, ∑ u ∈ S, if c v = c u then (edgeWeightAt p m v u : ℝ) else 0 by ring]
  have row (v : GraphSpectrum.Sector ℓ k) :
      (∑ u : GraphSpectrum.Sector ℓ k,
        if v.val ∈ S ∧ u.val ∈ S ∧ c v.val = c u.val then
          (edgeWeightAt p m v.val u.val : ℝ) else 0) =
      if v.val ∈ S then ∑ u ∈ S,
        if c v.val = c u then (edgeWeightAt p m v.val u : ℝ) else 0 else 0 := by
    by_cases hv : v.val ∈ S
    · simp only [hv, true_and, ite_true, ite_and]
      exact sum_on_subset S hS (fun u =>
        if c v.val = c u then (edgeWeightAt p m v.val u : ℝ) else 0)
    · simp [hv]
  simp_rw [row]
  exact sum_on_subset S hS (fun v =>
    ∑ u ∈ S, if c v = c u then (edgeWeightAt p m v u : ℝ) else 0)

private theorem signed_edge_energy {ℓ : ℕ} (S : Finset (Vertex ℓ)) (c : Vertex ℓ → Bool)
    (v u : Vertex ℓ) (w : ℝ) :
    w * (subsetSign S c v + subsetSign S c u) ^ 2 =
      (if v ∈ S ∧ u ∉ S then w else 0) + (if u ∈ S ∧ v ∉ S then w else 0) +
        4 * (if v ∈ S ∧ u ∈ S ∧ c v = c u then w else 0) := by
  by_cases hv : v ∈ S <;> by_cases hu : u ∈ S <;>
    cases hcv : c v <;> cases hcu : c u <;>
      norm_num [subsetSign, SectorKernel.sign, hv, hu, hcv, hcu] <;> ring

private theorem subset_energy {ℓ k p t : ℕ} (m : Fin p → Fin ℓ × Fin ℓ) (d : Fin t → Fin ℓ)
    (S : Finset (Vertex ℓ)) (hS : S ⊆ vertexSet ℓ k) (c : Vertex ℓ → Bool) :
    RayleighMin.quadratic (GraphSpectrum.matrix (k := k) p t m d)
      (fun v => subsetSign S c v.val) =
      2 * (loopSum p t m d S : ℝ) + (cutWeight p m S : ℝ) +
        4 * (RepairModel.edgeCost p m S c : ℝ) := by
  rw [GraphSpectrum.matrix_eq, WeightedForm.quadratic_energy]
  · have hLoop : (∑ v : GraphSpectrum.Sector ℓ k,
        GraphSpectrum.loop p t m d v * subsetSign S c v.val ^ 2) = (loopSum p t m d S : ℝ) := by
      simp only [subsetSign_sq, GraphSpectrum.loop, mul_ite, mul_one, mul_zero, loopSum]
      push_cast
      exact sum_on_subset S hS (fun v => (loopWeightAt p t m d v : ℝ))
    have hRev : (∑ v : GraphSpectrum.Sector ℓ k, ∑ u : GraphSpectrum.Sector ℓ k,
        if u.val ∈ S ∧ v.val ∉ S then (edgeWeightAt p m v.val u.val : ℝ) else 0) =
        (cutWeight p m S : ℝ) := by
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun u _ => ?_) (cut_on_sector m S hS)
      rw [GraphEdges.weight_symm p m u.val v.val]
    simp only [hLoop, GraphSpectrum.edge]
    simp_rw [signed_edge_energy, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [cut_on_sector m S hS, hRev, same_color_on_subset m S hS]
    ring
  · intro v
    simp only [GraphSpectrum.edge, GraphEdges.weight_diag, Nat.cast_zero]
  · intro v u
    rw [GraphSpectrum.edge, GraphSpectrum.edge, GraphEdges.weight_symm p m v.val u.val]

/-- Every nonempty subset gives a signless Rayleigh upper bound with the actual cut weight
and the minimum repair cost over all colorings of the subset. This is the upper half of
Theorem 24 on the degree-zero Khovanov sector, in the source Rayleigh model. -/
theorem sector_ground_le_four_repair_cut {ℓ p t : ℕ} (k : ℕ)
    (m : Fin p → Fin ℓ × Fin ℓ) (d : Fin t → Fin ℓ) (S : Finset (Vertex ℓ))
    (hS : S ⊆ vertexSet ℓ k) (hne : S.Nonempty) :
    GraphSpectrum.ground k p t m d ≤
      4 * ((RepairModel.totalMin p t m d S : ℝ) + (cutWeight p m S : ℝ)) / S.card := by
  obtain ⟨c, hc⟩ := RepairModel.totalMin_attained p t m d S
  let x : GraphSpectrum.Sector ℓ k → ℝ := fun v => subsetSign S c v.val
  have hx : x ≠ 0 := by
    obtain ⟨v, hv⟩ := hne
    intro h
    have hvx := congrFun h ⟨v, hS hv⟩
    exact SectorKernel.sign_ne_zero c v (by simpa [x, subsetSign, hv] using hvx)
  have hMass : RayleighMin.mass x = (S.card : ℝ) := by
    unfold RayleighMin.mass x
    simp_rw [subsetSign_sq]
    rw [sum_on_subset S hS (fun _ => (1 : ℝ))]
    simp
  have hBound := RayleighMin.bottom_le (GraphSpectrum.matrix (k := k) p t m d) x hx
  rw [RayleighMin.quotient, hMass] at hBound
  change RayleighMin.quadratic (GraphSpectrum.matrix (k := k) p t m d)
    (fun v => subsetSign S c v.val) / S.card ≥ _ at hBound
  rw [subset_energy m d S hS c] at hBound
  refine hBound.trans ((div_le_div_iff_of_pos_right (by exact_mod_cast hne.card_pos)).2 ?_)
  rw [← hc, RepairModel.cost]
  push_cast
  have hLoop : 0 ≤ (loopSum p t m d S : ℝ) := by
    unfold loopSum
    push_cast
    exact Finset.sum_nonneg fun v _ => GraphSpectrum.loop_nonneg p t m d
      (k := k) ⟨v, hS ‹_›⟩
  have hCut : 0 ≤ (cutWeight p m S : ℝ) := by
    unfold cutWeight
    push_cast
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [hLoop, hCut]

/-- The minimum over all nonempty subsets in Eq. (8.1) is attained in every nonempty
sector and bounds its actual ground energy as in the upper half of Theorem 24. -/
theorem sector_cheeger_upper {ℓ p t : ℕ} (k : ℕ)
    (m : Fin p → Fin ℓ × Fin ℓ) (d : Fin t → Fin ℓ) (hV : (vertexSet ℓ k).Nonempty) :
    let ψ := fun S : Finset (Vertex ℓ) =>
      ((RepairModel.totalMin p t m d S : ℝ) + (cutWeight p m S : ℝ)) / S.card
    ∃ S ⊆ vertexSet ℓ k, S.Nonempty ∧
      (∀ T ⊆ vertexSet ℓ k, T.Nonempty → ψ S ≤ ψ T) ∧ GraphSpectrum.ground k p t m d ≤ 4 * ψ S := by
  dsimp only
  let ψ := fun S : Finset (Vertex ℓ) =>
    ((RepairModel.totalMin p t m d S : ℝ) + (cutWeight p m S : ℝ)) / S.card
  classical
  let candidates := (vertexSet ℓ k).powerset.filter Finset.Nonempty
  have hCandidates : candidates.Nonempty :=
    ⟨vertexSet ℓ k, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hV⟩⟩
  obtain ⟨S, hS, hMin⟩ := Finset.exists_min_image candidates ψ hCandidates
  have hSubset := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hNonempty := (Finset.mem_filter.mp hS).2
  refine ⟨S, hSubset, hNonempty, fun T hT hTne => ?_, ?_⟩
  · exact hMin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hTne⟩)
  · simpa only [mul_div_assoc] using sector_ground_le_four_repair_cut k m d S hSubset hNonempty

/-- The source sector matrix is symmetric with its computed edge multiplicities. -/
theorem sector_isHermitian {ℓ p t : ℕ} (k : ℕ)
    (m : Fin p → Fin ℓ × Fin ℓ) (d : Fin t → Fin ℓ) :
    Matrix.IsHermitian (GraphSpectrum.matrix (k := k) p t m d : Matrix _ _ ℝ) := by
  change (GraphSpectrum.matrix (k := k) p t m d : Matrix _ _ ℝ)ᴴ =
    GraphSpectrum.matrix (k := k) p t m d
  ext i j
  change star (GraphSpectrum.matrix p t m d j i) = GraphSpectrum.matrix p t m d i j
  rw [star_trivial, GraphSpectrum.matrix_eq]
  simp only [WeightedForm.matrix]
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), GraphSpectrum.edge]
    rw [GraphEdges.weight_symm p m j.val i.val]

private theorem eigenvalue_le_bottom {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V)
    (hi : ∀ j, hA.eigenvalues i ≤ hA.eigenvalues j) :
    hA.eigenvalues i ≤ RayleighMin.bottom A := by
  let μ := hA.eigenvalues i
  let U := Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have hShift : (Matrix.diagonal (fun j => hA.eigenvalues j - μ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => sub_nonneg.mpr (hi j)
  have hDiag : Matrix.diagonal (fun _ : V => μ) = μ • 1 := by
    ext j k
    by_cases hjk : j = k <;> simp [Matrix.diagonal, hjk]
  have hRewrite : A - μ • 1 = U (Matrix.diagonal (fun j => hA.eigenvalues j - μ)) := by
    calc
      _ = U (Matrix.diagonal hA.eigenvalues) - μ • 1 := by
        congr 1
        exact hA.spectral_theorem
      _ = _ := by
        rw [← Matrix.diagonal_sub hA.eigenvalues (fun _ : V => μ), hDiag,
          map_sub, map_smul, map_one]
  have hPSD : (A - μ • 1).PosSemidef := by
    rw [hRewrite]
    exact hShift.mul_mul_conjTranspose_same _
  unfold RayleighMin.bottom
  apply le_csInf
  · let x : V → ℝ := Pi.single i 1
    exact ⟨_, x, fun h => by simpa [x] using congrFun h i, rfl⟩
  · rintro q ⟨x, hx, hq⟩
    change q = RayleighMin.quotient A x at hq
    change μ ≤ q
    rw [hq]
    change μ ≤ RayleighMin.quadratic A x / RayleighMin.mass x
    rw [le_div_iff₀ (RayleighMin.mass_pos x hx)]
    have hEnergy := hPSD.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hEnergy
    have hMass : x ⬝ᵥ x = RayleighMin.mass x := by
      simp only [dotProduct, RayleighMin.mass, pow_two]
    have hForm : x ⬝ᵥ (A *ᵥ x) = RayleighMin.quadratic A x := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, RayleighMin.quadratic]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hMass, hForm] at hEnergy
    exact sub_nonneg.mp hEnergy

/-- The smallest eigenvalue of the actual Khovanov sector matrix satisfies the upper half of
Theorem 24, with an attained minimum in Eq. (8.1) over all nonempty subsets. -/
theorem sector_min_eigenvalue_le_four_cheeger {ℓ p t : ℕ} (k : ℕ)
    (m : Fin p → Fin ℓ × Fin ℓ) (d : Fin t → Fin ℓ) (hV : (vertexSet ℓ k).Nonempty) :
    let hQ := sector_isHermitian k m d
    let ψ := fun S : Finset (Vertex ℓ) =>
      ((RepairModel.totalMin p t m d S : ℝ) + (cutWeight p m S : ℝ)) / S.card
    ∃ i : GraphSpectrum.Sector ℓ k, (∀ j, hQ.eigenvalues i ≤ hQ.eigenvalues j) ∧
      ∃ S ⊆ vertexSet ℓ k, S.Nonempty ∧
        (∀ T ⊆ vertexSet ℓ k, T.Nonempty → ψ S ≤ ψ T) ∧ hQ.eigenvalues i ≤ 4 * ψ S := by
  dsimp only
  let hQ := sector_isHermitian k m d
  obtain ⟨v, hv⟩ := hV
  have huniv : (Finset.univ : Finset (GraphSpectrum.Sector ℓ k)).Nonempty := ⟨⟨v, hv⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hQ.eigenvalues huniv
  have hi' j := hi j (Finset.mem_univ j)
  obtain ⟨S, hS, hSne, hMin, hUpper⟩ := sector_cheeger_upper k m d ⟨v, hv⟩
  exact ⟨i, hi', S, hS, hSne, hMin, (eigenvalue_le_bottom hQ i hi').trans hUpper⟩

end

end Qatlib.Papers.KhovanovHom25
