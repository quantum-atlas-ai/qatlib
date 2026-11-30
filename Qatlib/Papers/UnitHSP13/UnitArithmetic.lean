/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilation periods and arithmetic output

[EisentragerHallgrenKitaevSong2013] use a dilation of the embedded
ring of integers. Two dilates coincide exactly when their quotient
comes from an embedded unit. A recovered basis of the actual
logarithmic unit lattice gives integer coordinates modulo roots
of unity. The Gaussian width and reciprocal grid scale have
dyadic bounds polynomial in the degree and discriminant length.
-/

@[expose] public section

namespace Qatlib.Papers.UnitHSP13.UnitArithmetic

open Module NumberField NumberField.Units
open NumberField.mixedEmbedding
open scoped NumberField

/-- The set produced by multiplying a subring by one ambient unit. -/
def dilated {A : Type*} [CommRing A] (R : Subring A) (u : Aˣ) : Set A :=
  (fun x => (u : A) * x) '' (R : Set A)

/-- The stabilizer of subring dilation is the image of its group of units. -/
theorem dilated_eq_iff {A : Type*} [CommRing A] (R : Subring A) (u v : Aˣ) :
    dilated R u = dilated R v ↔
      u⁻¹ * v ∈ (Units.map R.subtype.toMonoidHom).range := by
  constructor
  · intro h
    have hu₀ : (u : A) ∈ dilated R u := ⟨1, R.one_mem, mul_one _⟩
    have hv₀ : (v : A) ∈ dilated R v := ⟨1, R.one_mem, mul_one _⟩
    rw [h] at hu₀
    rw [← h] at hv₀
    obtain ⟨a, ha, hae⟩ := hu₀
    obtain ⟨b, hb, hbe⟩ := hv₀
    have ha' : a = (↑(v⁻¹ * u) : A) := by
      change (v : A) * a = (u : A) at hae
      calc
        a = (↑v⁻¹ : A) * ((v : A) * a) := by simp [← mul_assoc]
        _ = _ := by rw [hae]; rfl
    have hb' : b = (↑(u⁻¹ * v) : A) := by
      change (u : A) * b = (v : A) at hbe
      calc
        b = (↑u⁻¹ : A) * ((u : A) * b) := by simp [← mul_assoc]
        _ = _ := by rw [hbe]; rfl
    have hm : b * a = 1 := by
      rw [ha', hb']
      change (↑((u⁻¹ * v) * (v⁻¹ * u)) : A) = 1
      simp [mul_assoc]
    let c : Rˣ :=
      ⟨⟨b, hb⟩, ⟨a, ha⟩, Subtype.ext hm, Subtype.ext (by simpa [mul_comm] using hm)⟩
    exact ⟨c, Units.ext hb'⟩
  · rintro ⟨c, hc⟩
    have hv : v = u * Units.map R.subtype.toMonoidHom c := by rw [hc]; simp
    have hval : (v : A) = (u : A) * (c.val : A) := congrArg Units.val hv
    have hinv : (c.val : A) * (c.inv : A) = 1 := congrArg Subtype.val c.val_inv
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(c.inv : A) * y, R.mul_mem c.inv.property hy, ?_⟩
      change (v : A) * ((c.inv : A) * y) = (u : A) * y
      rw [hval, mul_assoc, ← mul_assoc (c.val : A) (c.inv : A) y, hinv, one_mul]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(c.val : A) * y, R.mul_mem c.val.property hy, ?_⟩
      change (u : A) * ((c.val : A) * y) = (v : A) * y
      rw [hval, mul_assoc]

variable (K : Type*) [Field K]

/-- The embedded integral points in the mixed real and complex space. -/
noncomputable def integerImage : Subring (mixedSpace K) :=
  ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).range

/-- The dilation collision relation for the actual embedded ring of integers. -/
theorem integerDilation_collision (u v : (mixedSpace K)ˣ) :
    dilated (integerImage K) u = dilated (integerImage K) v ↔
      u⁻¹ * v ∈ (Units.map (integerImage K).subtype.toMonoidHom).range :=
  dilated_eq_iff _ _ _

variable [NumberField K]

/-- Exact lattice coordinates for the free part of the arithmetic unit group. -/
noncomputable def coordinates_from_recovered_basis {r : ℕ}
    (b : Basis (Fin r) ℤ (unitLattice K)) :=
  (logEmbeddingEquiv K).trans (b.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)))

/-- The arithmetic free rank counts real embeddings and conjugate pairs. -/
theorem free_rank :
    finrank ℤ (unitLattice K) =
      InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K - 1 := by
  rw [unitLattice_rank, Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- Binary magnitude length of the actual discriminant. -/
noncomputable def discrBits : ℕ := (discr K).natAbs.log2 + 1

/-- The discriminant magnitude is below the corresponding dyadic bound. -/
theorem discr_below_dyadic : (discr K).natAbs < 2 ^ discrBits K := by
  apply (Nat.log2_lt (by simpa using discr_ne_zero K)).mp
  exact Nat.lt_succ_self _

/-- The Gaussian width from Theorem 5.7, with a positive discriminant magnitude. -/
noncomputable def gaussianWidth (n D : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * Real.sqrt ((n : ℝ) * D)

/-- The reciprocal straddle spacing in Theorem 5.7. -/
noncomputable def inverseSpacing (n D : ℕ) : ℝ :=
  4 * (n : ℝ) * (gaussianWidth n D * Real.sqrt n) ^ (2 * n)

/-- The degree and input width give a dyadic bound on the Gaussian width. -/
theorem gaussianWidth_le {n D b : ℕ} (hn : 0 < n) (hD : 0 < D) (hb : D < 2 ^ b) :
    gaussianWidth n D ≤ (2 : ℝ) ^ (3 * n + b) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast Nat.succ_le_of_lt hD
  have hn₂ : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hD₂ : (D : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hb.le
  have hs : Real.sqrt ((n : ℝ) * D) ≤ (2 : ℝ) ^ (n + b) := by
    rw [pow_add]
    exact (Real.sqrt_le_self_iff.mpr (.inr (one_le_mul_of_one_le_of_one_le hn₁ hD₁))).trans
      (mul_le_mul hn₂ hD₂ (Nat.cast_nonneg _) (by positivity))
  calc
    _ ≤ (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n + b) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Although the reciprocal grid spacing is large, its sufficient
dyadic width is polynomial in the degree and binary discriminant length. -/
theorem inverseSpacing_le {n D b : ℕ} (hn : 0 < n) (hD : 0 < D) (hb : D < 2 ^ b) :
    inverseSpacing n D ≤ (2 : ℝ) ^ (2 + n + (4 * n + b) * (2 * n)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have hn₂ : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hscale : 4 * (n : ℝ) ≤ (2 : ℝ) ^ (2 + n) := by
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hn₂ (by norm_num)
  have hbase : gaussianWidth n D * Real.sqrt n ≤ (2 : ℝ) ^ (4 * n + b) := by
    calc
      _ ≤ (2 : ℝ) ^ (3 * n + b) * (2 : ℝ) ^ n :=
        mul_le_mul (gaussianWidth_le hn hD hb) ((Real.sqrt_le_self_iff.mpr (.inr hn₁)).trans hn₂)
          (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hnonneg : 0 ≤ gaussianWidth n D * Real.sqrt n := by unfold gaussianWidth; positivity
  unfold inverseSpacing
  calc
    _ ≤ (2 : ℝ) ^ (2 + n) * ((2 : ℝ) ^ (4 * n + b)) ^ (2 * n) :=
      mul_le_mul hscale (pow_le_pow_left₀ hnonneg hbase _) (pow_nonneg hnonneg _) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- The actual field degree and discriminant width suffice for the
paper's straddle grid parameter. -/
theorem field_spacing_bound :
    let n := finrank ℚ K
    let b := discrBits K
    inverseSpacing n (discr K).natAbs ≤ (2 : ℝ) ^ (2 + n + (4 * n + b) * (2 * n)) := by
  have hD : 0 < (discr K).natAbs := Nat.pos_of_ne_zero (by simpa using discr_ne_zero K)
  exact inverseSpacing_le Module.finrank_pos hD (discr_below_dyadic K)

end Qatlib.Papers.UnitHSP13.UnitArithmetic
