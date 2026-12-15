/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.SubsetWalk.JohnsonFind.JohnsonWalk
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
public import Qatlib.Concepts.Search.Walks.WalkSearch.MainResults.PhaseGap

@[expose] public section

/-!
# Uniform states on Johnson vertices

A finite ground set is represented by `Fin n`. The basis consists of its actual `r`-element
subsets. The uniform state assigns equal positive amplitude to every subset, so its marked
Born mass is the combinatorial marked fraction. We use the normalized Johnson transition
matrix of [Tani2009] and treat the full-set vertex separately.
-/

namespace Qatlib.Concepts.SubsetWalk.JohnsonFind

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.WalkSearch.MainResults.PhaseGap
open scoped BigOperators

/-- There is an actual vertex whenever the subset size fits in the ground set. -/
theorem vertex_nonempty {n r : ℕ} (h : r ≤ n) : Nonempty (Vertex n r) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using h)
  exact ⟨⟨s, hs⟩⟩

/-- The squared normalization denominator counts all size-`r` subsets. -/
theorem card_vertex (n r : ℕ) : Fintype.card (Vertex n r) = n.choose r := by
  classical
  let e : Vertex n r ≃ {s // s ∈ (Finset.univ : Finset (Fin n)).powersetCard r} :=
    { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The uniform positive-amplitude superposition of the actual subset basis. -/
noncomputable def uniformState (n r : ℕ) : QState (Vertex n r) :=
  fun _ => ((Real.sqrt (Fintype.card (Vertex n r) : ℝ))⁻¹ : ℝ)

/-- Measuring a uniformly prepared subset lands in a marked family with its exact fraction. -/
theorem uniform_marked_mass {n r : ℕ} (hr : r ≤ n) (M : Finset (Vertex n r)) :
    MeasureProb (uniformState n r) M = (M.card : ℝ) / (n.choose r : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card (Vertex n r) := by
    let _ := vertex_nonempty hr
    exact_mod_cast Fintype.card_pos
  unfold MeasureProb BornProb uniformState
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
    (Real.sqrt (Fintype.card (Vertex n r) : ℝ))⁻¹), inv_pow,
    Real.sq_sqrt hN.le, Finset.sum_const, nsmul_eq_mul]
  rw [card_vertex, div_eq_mul_inv]

/-- For a feasible subset size, the uniform subset vector has unit Euclidean norm. -/
theorem uniform_normalized {n r : ℕ} (hr : r ≤ n) : Normalized (uniformState n r) := by
  change MeasureProb (uniformState n r) Finset.univ = 1
  rw [uniform_marked_mass hr, Finset.card_univ, card_vertex]
  exact div_self (by exact_mod_cast (Nat.choose_pos hr).ne')

/-- If the Johnson kernel contracts squared Euclidean length on zero-mean vectors by
`(1 - 1/r)²`, each normalized real eigenmode in that subspace has folded Szegedy angle
`2 arccos |λ|` at least `2/√r`. The caller supplies the contraction bound. -/
theorem balanced_johnson_folded_angle {n r : ℕ} (hr : 2 ≤ r)
    (hgap : ∀ w : Vertex n r → ℝ, (∑ j, w j) = 0 →
      ∑ i, (∑ j, johnsonKernel (n := n) (r := r) i j * w j) ^ 2 ≤
        (1 - 1 / (r : ℝ)) ^ 2 * ∑ i, (w i) ^ 2)
    (v : Vertex n r → ℝ) (hmean : ∑ j, v j = 0) (hnorm : ∑ j, v j ^ 2 = 1)
    (lam : ℝ) (hmode : ∀ i, (∑ j, johnsonKernel (n := n) (r := r) i j * v j) = lam * v i) :
    2 / Real.sqrt r ≤ phaseGap |lam| := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hd : 0 < 1 / (r : ℝ) := by positivity
  have hd' : 1 / (r : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hr'
  have hc := hgap v hmean
  simp only [hmode, mul_pow, ← Finset.mul_sum, hnorm, mul_one] at hc
  have hb : |lam| ≤ 1 - 1 / (r : ℝ) := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hd')
    simpa only [sq_abs] using hc
  have h := phaseGap_ge_two_sqrt_gap hd hd'
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h
  calc
    2 / Real.sqrt r ≤ phaseGap (1 - 1 / (r : ℝ)) := by simpa [div_eq_mul_inv] using h
    _ ≤ phaseGap |lam| := mul_le_mul_of_nonneg_left (Real.arccos_le_arccos hb) (by norm_num)

/-- At full subset size the unique candidate is the entire population. -/
def fullVertex (n : ℕ) : Vertex n n := ⟨Finset.univ, by simp⟩

/-- A full-size vertex agrees with the whole ground set. -/
theorem eq_full_vertex {n : ℕ} (v : Vertex n n) : v = fullVertex n := by
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp [fullVertex, v.property])

end Qatlib.Concepts.SubsetWalk.JohnsonFind
