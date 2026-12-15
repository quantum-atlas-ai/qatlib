/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Arithmetic.FiniteLatticeIO.DetPrecision
public import Qatlib.Concepts.Algebraic.Arithmetic.FiniteLatticeIO.GridBounds
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fixed-degree unit group output and its precision

[Hallgren2005] uses an integral multiplication table and studies cost as a
function of the discriminant length at fixed field degree. The output is
a basis of weighted unit logarithms. Its absolute determinant gives the
regulator; finite entry precision suffices to approximate it. The actual
logarithmic lattice, its rank and its torsion are those of the number field.
-/

@[expose] public section

namespace Qatlib.Papers.Hallgren05.UnitLattice

open Module NumberField NumberField.Units NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open Qatlib.Concepts.FiniteLatticeIO.DetPrecision
open Qatlib.Concepts.FiniteLatticeIO.GridBounds
open scoped BigOperators NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Bit length of the absolute discriminant, in a binary magnitude encoding. -/
noncomputable def discriminantBits : ℕ := (Int.natAbs (discr K)).log2 + 1

/-- The coefficient portion of the signed integral multiplication table.
Use one sign bit and at least one magnitude bit for every entry. -/
noncomputable def tableBits
    (b : Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) : ℕ :=
  ∑ i, ∑ j, ∑ k, ((Int.natAbs (b.repr (b i * b j) k)).log2 + 2)

/-- A per-entry width bounded by the degree times the discriminant length
gives the corresponding total coefficient bound. The choice of a basis
with this width is supplied separately. -/
theorem tableBits_le (b : Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K))
    (hw : ∀ i j k, (Int.natAbs (b.repr (b i * b j) k)).log2 + 2 ≤
      Module.finrank ℚ K * (discriminantBits K + 1)) :
    tableBits K b ≤ Module.finrank ℚ K ^ 4 * (discriminantBits K + 1) := by
  unfold tableBits
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℚ K), ∑ _ : Fin (Module.finrank ℚ K),
        ∑ _ : Fin (Module.finrank ℚ K), Module.finrank ℚ K * (discriminantBits K + 1) :=
      Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hw i j k)))
    _ = _ := by simp; ring

/-- The rank of the actual logarithmic lattice is the number of infinite
places minus one, counting a complex-conjugate pair once. -/
theorem log_rank :
    Module.finrank ℤ (unitLattice K) = nrRealPlaces K + nrComplexPlaces K - 1 := by
  rw [unitLattice_rank, Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- Logarithmic coordinates lose exactly the roots of unity. -/
theorem log_zero_iff_torsion (u : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul u) = 0 ↔ u ∈ torsion K :=
  logEmbedding_eq_zero_iff

/-- The fundamental units together with torsion give the exact arithmetic
output represented by lattice coordinates. -/
theorem unit_output (u : (𝓞 K)ˣ) :
    ∃! z : torsion K × (Fin (Units.rank K) → ℤ),
      u = z.1 * ∏ i, (fundSystem K i) ^ (z.2 i) :=
  exist_unique_eq_mul_prod K u

/-- Weighted logarithms of a unit family with one infinite place
removed and the retained coordinates reindexed. Rows are units. -/
noncomputable def logTable (u : Fin (Units.rank K) → (𝓞 K)ˣ) (w : InfinitePlace K)
    (e : {v : InfinitePlace K // v ≠ w} ≃ Fin (Units.rank K)) :
    Matrix (Fin (Units.rank K)) (Fin (Units.rank K)) ℝ :=
  Matrix.reindex e e (Matrix.of fun i j : {v : InfinitePlace K // v ≠ w} =>
    (mult j.val : ℝ) * Real.log (j.val (u (e i) : K)))

/-- The determinant of this exact basis gives the regulator. -/
theorem logTable_det (u : Fin (Units.rank K) → (𝓞 K)ˣ)
    (hu : Subgroup.closure (Set.range u) ⊔ torsion K = ⊤) (w : InfinitePlace K)
    (e : {v : InfinitePlace K // v ≠ w} ≃ Fin (Units.rank K)) :
    |(logTable K u w e).det| = regulator K := by
  classical
  rw [logTable, Matrix.det_reindex_self, ← regOfFamily_eq_det u w e]
  have h := regOfFamily_div_regulator u
  rw [hu, Subgroup.index_top, Nat.cast_one] at h
  exact (div_eq_one_iff_eq (regulator_ne_zero K)).mp h

/-- An enclosure for rounded logarithms yields a regulator precision
guarantee at a supplied dyadic entry width. -/
theorem regulator_precision (u : Fin (Units.rank K) → (𝓞 K)ˣ)
    (hu : Subgroup.closure (Set.range u) ⊔ torsion K = ⊤) (w : InfinitePlace K)
    (e : {v : InfinitePlace K // v ≠ w} ≃ Fin (Units.rank K))
    (approx : Matrix (Fin (Units.rank K)) (Fin (Units.rank K)) ℝ)
    (B tol : ℝ) (p : ℕ)
    (hB : 1 ≤ B) (hexact : ∀ i j, |logTable K u w e i j| ≤ B)
    (happrox : ∀ i j, |approx i j| ≤ B)
    (he : ∀ i j, |approx i j - logTable K u w e i j| ≤ 1 / (2 : ℝ) ^ p)
    (hprec : ((Units.rank K).factorial : ℝ) * (Units.rank K : ℝ) * B ^ Units.rank K ≤
      tol * (2 : ℝ) ^ p) :
    abs (|approx.det| - regulator K) ≤ tol := by
  rw [← logTable_det K u hu w e]
  exact dyadic_det_precision approx (logTable K u w e) B tol hB happrox hexact he hprec

/-- For repetitions of the same finite Fourier readout in Algorithm 3.1,
the retained frequencies have dual-lattice accuracy `1/q`. Their mass
bounds the probability of missing every retained frequency, and each trial
makes one grid-oracle call. The lattice counts, the Fourier mass bound and
the rounding certificate are supplied by the grid sampler. -/
theorem repeated_grid_readout {r : ℕ} (L : AddSubgroup (Fin r → ℝ))
    (retained : Finset (Fin r → ℤ)) (mass : (Fin r → ℤ) → ℝ)
    (q N n k D D' : ℝ) (primal runs : ℕ)
    (hq : 0 < q) (hN : 0 < N) (hn : 0 < n) (hk : 1 ≤ k)
    (hD' : 0 < D') (hdet : D * D' = 1)
    (hprimal : q ^ r / (2 * D) ≤ primal)
    (hdual : (N / n) ^ r / (2 * D') ≤ retained.card)
    (hmass : ∀ f ∈ retained, (primal : ℝ) / (2 * (q * N * k) ^ r) ≤ mass f)
    (htotal : ∑ f ∈ retained, mass f ≤ 1)
    (hround : ∀ f ∈ retained, ∃ w ∈ L, ∀ i, |(f i : ℝ) - k * q * w i| ≤ 1) :
    (∀ f ∈ retained, ∃ w ∈ L, ∀ i, |(f i : ℝ) / (k * q) - w i| ≤ 1 / q) ∧
      (1 - ∑ f ∈ retained, mass f) ^ runs ≤
        Real.exp (-(runs : ℝ) / (8 * (n * k) ^ r)) ∧
      (Finset.univ : Finset (Fin runs)).card = runs := by
  refine ⟨?_, ?_, by simp⟩
  · intro f hf
    obtain ⟨w, hw, hclose⟩ := hround f hf
    exact ⟨w, hw, fun i => frequency_error k q (f i) (w i) hk hq (hclose i)⟩
  · have hcard : (primal : ℝ) * retained.card / (2 * (q * N * k) ^ r) ≤
        ∑ f ∈ retained, mass f := calc
      _ = ∑ _f ∈ retained, (primal : ℝ) / (2 * (q * N * k) ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum hmass
    have hmassLower := (probability_from_counts r q N n k D D' primal retained.card
      hq hN hn (zero_lt_one.trans_le hk) hD' hdet hprimal hdual).trans hcard
    let p := ∑ f ∈ retained, mass f
    have hone : 1 - p ≤ Real.exp (-p) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
    calc
      _ ≤ (Real.exp (-p)) ^ runs := pow_le_pow_left₀ (sub_nonneg.mpr htotal) hone runs
      _ = Real.exp (-(runs : ℝ) * p) := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmassLower
          (neg_nonpos.mpr (Nat.cast_nonneg runs)))

end Qatlib.Papers.Hallgren05.UnitLattice
