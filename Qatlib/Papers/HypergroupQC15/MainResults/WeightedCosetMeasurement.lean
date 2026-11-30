/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Weighted coset measurement

[BermejoVegaZatloukal2015], Corollary 1
([arXiv:1509.05806v2](https://arxiv.org/abs/1509.05806v2)).
In an orthonormal coordinate basis, the inverse Fourier image of the trivial character
has amplitudes proportional to the square roots of the hypergroup weights. Coordinate
projection onto a coset gives the weighted coset state with the stated Born probability.
The results take the coset blocks and the Fourier image as coordinate data. Identifying
these blocks with joint Pauli eigenspaces requires the hypergroup character theory.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.HypergroupQC15.MainResults

open scoped BigOperators

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The total weight on a finite block of basis labels. -/
def cosetWeight (w : T → ℝ) (s : Finset T) : ℝ :=
  ∑ x ∈ s, w x

/-- A ket supported on `s`, whose nonzero coordinates are `√(w x / mass)`. -/
def weightedCosetKet (w : T → ℝ) (s : Finset T) (mass : ℝ) : EuclideanSpace ℂ T :=
  WithLp.toLp 2 (fun x => if x ∈ s then (Real.sqrt (w x / mass) : ℂ) else 0)

/-- The Euclidean square norm is the fraction of weight on the selected block. -/
private theorem norm_weightedCosetKet_sq (w : T → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : Finset T) {mass : ℝ} (hm : 0 ≤ mass) :
    ‖weightedCosetKet w s mass‖ ^ 2 = cosetWeight w s / mass := by
  rw [EuclideanSpace.norm_sq_eq, cosetWeight, Finset.sum_div]
  calc
    _ = ∑ x : T, if x ∈ s then w x / mass else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ s
      · simp [weightedCosetKet, hx, Complex.norm_real, Real.norm_eq_abs,
          Real.sq_sqrt (div_nonneg (hw x) hm)]
      · simp [weightedCosetKet, hx]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp

/-- Projection onto a positive-weight coset of the inverse Fourier image of the trivial
character gives the normalized coset ket, scaled by the square root of its Born mass. -/
theorem weighted_coset_measurement (w : T → ℝ) (hw : ∀ x, 0 ≤ w x)
    (s : Finset T) (hs : 0 < cosetWeight w s)
    (ht : 0 < cosetWeight w Finset.univ) :
    let total := cosetWeight w Finset.univ
    let ψ := weightedCosetKet w Finset.univ total
    let projected : EuclideanSpace ℂ T := WithLp.toLp 2 (fun x => if x ∈ s then ψ x else 0)
    let coset := weightedCosetKet w s (cosetWeight w s)
    ‖ψ‖ = 1 ∧ ‖coset‖ = 1 ∧
      projected = (Real.sqrt (cosetWeight w s / total) : ℂ) • coset ∧
      ‖projected‖ ^ 2 = cosetWeight w s / total := by
  dsimp only
  have hproj :
      (WithLp.toLp 2 (fun x => if x ∈ s then
        weightedCosetKet w Finset.univ (cosetWeight w Finset.univ) x else 0) :
          EuclideanSpace ℂ T) = weightedCosetKet w s (cosetWeight w Finset.univ) := by
    ext x
    simp [weightedCosetKet]
  rw [hproj]
  have hunit (u : Finset T) (hu : 0 < cosetWeight w u) :
      ‖weightedCosetKet w u (cosetWeight w u)‖ = 1 := by
    have h := norm_weightedCosetKet_sq w hw u hu.le
    rw [div_self hu.ne'] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  refine ⟨hunit _ ht, hunit _ hs, ?_, norm_weightedCosetKet_sq w hw s ht.le⟩
  ext x
  by_cases hx : x ∈ s
  · have h := Real.sqrt_mul (div_nonneg hs.le ht.le) (w x / cosetWeight w s)
    rw [show cosetWeight w s / cosetWeight w Finset.univ * (w x / cosetWeight w s) =
      w x / cosetWeight w Finset.univ by field_simp] at h
    simpa [weightedCosetKet, hx, ← Complex.ofReal_mul] using congrArg Complex.ofReal h
  · simp [weightedCosetKet, hx]

/-- Weighted kets on disjoint blocks are orthogonal in the complex Euclidean inner
product. -/
theorem weighted_coset_kets_orthogonal (w : T → ℝ) {s t : Finset T}
    (hst : Disjoint s t) :
    inner ℂ (weightedCosetKet w s (cosetWeight w s))
      (weightedCosetKet w t (cosetWeight w t)) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ s
  · have hxt : x ∉ t := fun ht => Finset.disjoint_left.mp hst hx ht
    simp [weightedCosetKet, hxt]
  · simp [weightedCosetKet, hx]

end Qatlib.Papers.HypergroupQC15.MainResults
