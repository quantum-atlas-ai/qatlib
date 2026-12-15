/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.GaussianOracle.WeightedWindow
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous hiding promises and reciprocal readout

[EisentragerHallgrenKitaevSong2013] assumes a periodic, Lipschitz
oracle whose signatures have small overlap away from all periods.
For finite real signatures, independent copies exactly raise the
overlap to the copy count. A union bound adds the coordinate errors
from the phase-estimation readout. After exact reciprocal-basis
recovery, inverse transposition gives the corresponding primal basis.
-/

@[expose] public section

namespace Qatlib.Papers.UnitHSP13.OracleRecovery

open Qatlib.Concepts.GaussianOracle.WeightedWindow
open scoped BigOperators Matrix Classical

/-- The squared Euclidean distance of two finite real signatures. -/
def squareDistance {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  ∑ j, (f j - g j) ^ 2

/-- The positive shortest-vector and volume promises for a full real
lattice supplied by its nonsingular column basis. -/
structure LatticeBounds {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (minLength d : ℝ) : Prop where
  fullRank : IsUnit B.det
  positiveMin : 0 < minLength
  shortest : ∀ z : Fin m → ℤ, z ≠ 0 →
    minLength ^ 2 ≤ ∑ j, (B.mulVec (fun i => (z i : ℝ)) j) ^ 2
  cellVolume : |B.det| ≤ d

/-- A Euclidean shortest-vector promise ensures disjoint straddle
supports at sufficiently fine grid spacing, so the finite Gaussian
window of lattice points is normalized. -/
theorem basis_window_normalized {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℝ) (minLength d s ν : ℝ)
    (hB : LatticeBounds B minLength d) (hν : 0 < ν)
    (hwidth : (m : ℝ) * (2 * ν) ^ 2 ≤ minLength ^ 2)
    (points : Finset (Fin m → ℝ)) (hs : points.Nonempty) (register : Finset (Fin m → ℤ))
    (hpoints : ∀ x ∈ points, ∃ z : Fin m → ℤ, B.mulVec (fun i => (z i : ℝ)) = x)
    (hregister : ∀ x ∈ points, Qatlib.Concepts.GaussianOracle.Straddle.labelBox ν x ⊆ register) :
    overlap register (windowAmp s ν points) (windowAmp s ν points) = 1 := by
  apply window_normalized s ν points register hs hν hregister
  intro x hx y hy hxy
  obtain ⟨u, hu⟩ := hpoints x hx
  obtain ⟨v, hv⟩ := hpoints y hy
  have hne : u - v ≠ 0 := by
    intro h
    have he : u = v := sub_eq_zero.mp h
    exact hxy (hu.symm.trans (he ▸ hv))
  have hsub : B.mulVec (fun i => ((u - v) i : ℝ)) = x - y := by
    simp only [Pi.sub_apply, Int.cast_sub]
    exact (Matrix.mulVec_sub B _ _).trans (by rw [hu, hv])
  have hlow := hB.shortest (u - v) hne
  rw [hsub] at hlow
  by_contra! hn
  have hlt : ∑ i : Fin m, (x i - y i) ^ 2 < ∑ _ : Fin m, (2 * ν) ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    intro i _
    have hi := pow_lt_pow_left₀ (hn i) (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    simpa only [sq_abs] using hi
  have hlt' : ∑ i : Fin m, (x i - y i) ^ 2 < (m : ℝ) * (2 * ν) ^ 2 := by simpa using hlt
  exact (hlt'.not_ge (hwidth.trans hlow))

/-- Definition 1.1 for finite real signatures, with a positive radius
and a squared form of the Lipschitz condition. -/
structure SignaturePromise {V α : Type*} [NormedAddCommGroup V] [Fintype α]
    (L : AddSubgroup V) (a radius eps : ℝ) (f : V → α → ℝ) : Prop where
  speed : 0 ≤ a
  radius_pos : 0 < radius
  error_nonneg : 0 ≤ eps
  normalized : ∀ x, overlap Finset.univ (f x) (f x) = 1
  periodic : ∀ x, ∀ h ∈ L, f (x + h) = f x
  lipschitz : ∀ x y, squareDistance (f x) (f y) ≤ (a * ‖x - y‖) ^ 2
  separated : ∀ x y, (∀ h ∈ L, radius ≤ ‖x - y - h‖) →
    |overlap Finset.univ (f x) (f y)| ≤ eps

/-- A finite product signature for repeated copies of the same state. -/
def copies {α : Type*} (k : ℕ) (v : α → ℝ) (j : Fin k → α) : ℝ :=
  ∏ i, v (j i)

/-- Inner products multiply across copies, including the empty product. -/
theorem copies_overlap {α : Type*} [Fintype α] (k : ℕ) (u v : α → ℝ) :
    overlap Finset.univ (copies k u) (copies k v) = (overlap Finset.univ u v) ^ k := by
  unfold overlap copies
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin k) j => u j * v j)]
  simp

/-- For two unit signatures the squared distance is twice one minus
their overlap. -/
theorem squareDistance_unit {α : Type*} [Fintype α] (u v : α → ℝ)
    (hu : overlap Finset.univ u u = 1) (hv : overlap Finset.univ v v = 1) :
    squareDistance u v = 2 * (1 - overlap Finset.univ u v) := by
  unfold squareDistance
  calc
    _ = ∑ i, (u i * u i + v i * v i - 2 * (u i * v i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      change overlap Finset.univ u u + overlap Finset.univ v v -
        2 * overlap Finset.univ u v = _
      rw [hu, hv]
      ring

/-- The overlap of two unit signatures is in the interval from minus
one to one. -/
theorem unit_overlap_abs_le {α : Type*} [Fintype α] (u v : α → ℝ)
    (hu : overlap Finset.univ u u = 1) (hv : overlap Finset.univ v v = 1) :
    |overlap Finset.univ u v| ≤ 1 := by
  have hunit : overlap Finset.univ (fun i => -u i) (fun i => -u i) = 1 :=
    by simpa [overlap] using hu
  have hneg : overlap Finset.univ (fun i => -u i) v = -overlap Finset.univ u v :=
    by simp [overlap, Finset.sum_neg_distrib]
  have h₁ : 0 ≤ squareDistance u v := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h₂ : 0 ≤ squareDistance (fun i => -u i) v := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [squareDistance_unit u v hu hv] at h₁
  rw [squareDistance_unit _ _ hunit hv, hneg] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Repetition increases one minus a unit overlap by at most the
number of copies. -/
theorem one_sub_pow_le (c : ℝ) (hc : |c| ≤ 1) (k : ℕ) :
    1 - c ^ k ≤ (k : ℝ) * (1 - c) := by
  have hle := (le_abs_self c).trans hc
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : c ^ k ≤ 1 := (le_abs_self _).trans (by
      rw [abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg c) hc k)
    calc
      _ = (1 - c ^ k) + c ^ k * (1 - c) := by rw [pow_succ]; ring
      _ ≤ (k : ℝ) * (1 - c) + 1 * (1 - c) :=
        add_le_add ih (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hle))
      _ = _ := by rw [Nat.cast_succ]; ring

/-- Taking copies preserves periodicity, raises the distant overlap
bound to a power, and controls the new Lipschitz constant. -/
theorem copies_promise {V α : Type*} [NormedAddCommGroup V] [Fintype α]
    {L : AddSubgroup V} {a radius eps : ℝ} {f : V → α → ℝ}
    (h : SignaturePromise L a radius eps f) (k : ℕ) :
    SignaturePromise L (Real.sqrt k * a) radius (eps ^ k) (fun x => copies k (f x)) := by
  have hn (x : V) : overlap Finset.univ (copies k (f x)) (copies k (f x)) = 1 := by
    rw [copies_overlap, h.normalized, one_pow]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h.speed, h.radius_pos, pow_nonneg h.error_nonneg _,
    hn, ?_, ?_, ?_⟩
  · intro x p hp
    rw [h.periodic x p hp]
  · intro x y
    rw [squareDistance_unit _ _ (hn x) (hn y), copies_overlap]
    have hc := unit_overlap_abs_le (f x) (f y) (h.normalized x) (h.normalized y)
    calc
      _ ≤ (k : ℝ) * (2 * (1 - overlap Finset.univ (f x) (f y))) := by
        have hpow := one_sub_pow_le (overlap Finset.univ (f x) (f y)) hc k
        linarith
      _ = (k : ℝ) * squareDistance (f x) (f y) := by
        rw [squareDistance_unit _ _ (h.normalized x) (h.normalized y)]
      _ ≤ (k : ℝ) * (a * ‖x - y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (h.lipschitz x y) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        ring
  · intro x y hdist
    rw [copies_overlap, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.separated x y hdist) k

/-- Finite mass of an error event. -/
noncomputable def eventMass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (err : Ω → Prop) : ℝ :=
  ∑ x, if err x then w x else 0

/-- Lemma 6.2's one-coordinate bound gives the multi-coordinate
measurement penalty, with a joint outcome law and no independence premise. -/
theorem measurement_union_bound {Ω : Type*} [Fintype Ω] {m : ℕ}
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (err : Fin m → Ω → Prop)
    (q : ℕ) (δ ν : ℝ)
    (hc : ∀ i, eventMass w (err i) ≤ 1 / ((2 : ℝ) ^ q * (δ * ν))) :
    eventMass w (fun x => ∃ i, err i x) ≤ (m : ℝ) / ((2 : ℝ) ^ q * (δ * ν)) := by
  calc
    _ ≤ ∑ x : Ω, ∑ i : Fin m, if err i x then w x else 0 := by
      unfold eventMass
      apply Finset.sum_le_sum
      intro x _
      by_cases h : ∃ i, err i x
      · obtain ⟨i, hi⟩ := h
        rw [ite_eq_left (show ∃ j, err j x from ⟨i, hi⟩)]
        have hsingle := Finset.single_le_sum
          (f := fun j : Fin m => if err j x then w x else 0)
          (fun j _ => by split <;> simp [hw]) (Finset.mem_univ i)
        simpa [hi] using hsingle
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg (fun j _ => by split <;> simp [hw])
    _ = ∑ i, eventMass w (err i) := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ _ : Fin m, 1 / ((2 : ℝ) ^ q * (δ * ν)) := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, mul_one]

/-- If the reciprocal pairing is the identity, a recovered exact dual
basis determines the primal basis by inverse transpose. -/
theorem basis_from_reciprocal {m : ℕ} (D B : Matrix (Fin m) (Fin m) ℝ)
    (hD : IsUnit D.det) (hpair : Dᵀ * B = 1) : B = D⁻¹ᵀ := by
  have hdet : IsUnit (Dᵀ).det := by simpa using hD
  rw [Matrix.transpose_nonsing_inv]
  calc
    B = (Dᵀ)⁻¹ * (Dᵀ * B) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (Dᵀ)⁻¹ := by rw [hpair, Matrix.mul_one]

end Qatlib.Papers.UnitHSP13.OracleRecovery
