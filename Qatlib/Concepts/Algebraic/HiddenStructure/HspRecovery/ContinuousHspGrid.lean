/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Fourier grids for approximately hidden real periods

A real-space oracle has bounded response variation along a subgroup of periods and a
response gap for points separated from every translate. The finite grid uses the
maximum coordinate norm. Sampling at cell representatives incurs a Lipschitz error;
that error propagates to the finite dual Fourier coefficients and their squared
weights. When a wrapped grid shift represents periods, the character of the shift
controls leakage into the corresponding Fourier bin.
-/

namespace Qatlib.Concepts.HspRecovery.ContinuousHspGrid

open scoped BigOperators NNReal ComplexConjugate

/-- Real coordinates of the domain of an approximate hiding function. -/
abbrev RealPoint (ι : Type*) := ι → ℝ

/-- The finite grid is a product of cyclic coordinate sets. -/
abbrev CyclicGrid (ι : Type*) (q : ℕ) := ι → ZMod q

/-- On a real hidden-subgroup instance, shifts by periods change the response by at
most `ε`. Pairs at distance at least `r` from all period translates have response
distance at least `γ`. -/
structure ApproximatelyHides {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (P : AddSubgroup (RealPoint ι)) (f : RealPoint ι → E) (ε r γ : ℝ) : Prop where
  /-- Translation by a hidden period has bounded response error. -/
  periodic : ∀ x p, p ∈ P → dist (f (x + p)) (f x) ≤ ε
  /-- Points separated from the same period coset have separated responses. -/
  separated : ∀ x y, (∀ p ∈ P, r ≤ dist (x + p) y) → γ ≤ dist (f x) (f y)

variable {ι : Type*} [Fintype ι] {q : ℕ}

/-- Use the nonnegative residues as the grid representatives at spacing `h`. -/
noncomputable def gridPoint (h : ℝ) (x : CyclicGrid ι q) : RealPoint ι :=
  fun i => h * (x i).val

/-- Round each coordinate down to a grid residue. The box guarantee below
ensures that taking its residue does not wrap a coordinate. -/
noncomputable def cellIndex (h : ℝ) (y : RealPoint ι) : CyclicGrid ι q :=
  fun i => (Nat.floor (y i / h) : ZMod q)

omit [Fintype ι] in
/-- Rounding down locates a point in a cell of the finite rectangular grid. -/
theorem cell_index_bounds (h : ℝ) (hh : 0 < h) (y : RealPoint ι)
    (hy : ∀ i, 0 ≤ y i ∧ y i < h * q) (i : ι) :
    0 ≤ y i - gridPoint h (cellIndex (q := q) h y) i ∧
      y i - gridPoint h (cellIndex (q := q) h y) i ≤ h := by
  have hn : 0 ≤ y i / h := div_nonneg (hy i).1 hh.le
  have hv : Nat.floor (y i / h) < q :=
    (Nat.floor_lt hn).2 ((div_lt_iff₀' hh).2 (hy i).2)
  have hlow := (le_div_iff₀ hh).1 (Nat.floor_le hn)
  have hup := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (y i / h))
  simp only [gridPoint, cellIndex, ZMod.val_natCast_of_lt hv]
  constructor <;> linarith

/-- A point in the cell based at the given sample differs from it by at most
one mesh step in the maximum coordinate norm. -/
theorem cell_dist_le (h : ℝ) (hh : 0 ≤ h) (x : CyclicGrid ι q) (y : RealPoint ι)
    (hy : ∀ i, 0 ≤ y i - gridPoint h x i ∧ y i - gridPoint h x i ≤ h) :
    dist y (gridPoint h x) ≤ h := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hh).2
  intro i
  change ‖y i - gridPoint h x i‖ ≤ h
  rw [Real.norm_eq_abs, abs_of_nonneg (hy i).1]
  exact (hy i).2

variable {E : Type*} [NormedAddCommGroup E]

/-- The two response distances differ by at most the two Lipschitz rounding
errors. -/
theorem rounded_response_distance (f : RealPoint ι → E) (L : ℝ≥0)
    (hf : LipschitzWith L f) (h : ℝ) (x y : CyclicGrid ι q) (a b : RealPoint ι)
    (ha : dist a (gridPoint h x) ≤ h) (hb : dist b (gridPoint h y) ≤ h) :
    |dist (f (gridPoint h x)) (f (gridPoint h y)) - dist (f a) (f b)| ≤ 2 * (L : ℝ) * h := by
  have hA := (hf.dist_le_mul a (gridPoint h x)).trans (mul_le_mul_of_nonneg_left ha L.coe_nonneg)
  have hB := (hf.dist_le_mul b (gridPoint h y)).trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg)
  have hleft := dist_triangle4 (f (gridPoint h x)) (f a) (f b) (f (gridPoint h y))
  have hright := dist_triangle4 (f a) (f (gridPoint h x)) (f (gridPoint h y)) (f b)
  rw [dist_comm (f (gridPoint h x)) (f a)] at hleft
  rw [dist_comm (f (gridPoint h y)) (f b)] at hright
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Periodic pairs remain close after rounding both of them to grid points. -/
theorem rounded_period_error (P : AddSubgroup (RealPoint ι)) (f : RealPoint ι → E)
    {ε r γ : ℝ} (hf : ApproximatelyHides P f ε r γ)
    (L : ℝ≥0) (hL : LipschitzWith L f) (h : ℝ) (x y : CyclicGrid ι q)
    (a p : RealPoint ι) (hp : p ∈ P)
    (ha : dist a (gridPoint h x) ≤ h) (hb : dist (a + p) (gridPoint h y) ≤ h) :
    dist (f (gridPoint h x)) (f (gridPoint h y)) ≤ ε + 2 * (L : ℝ) * h := by
  have he := (abs_le.mp (rounded_response_distance f L hL h x y a (a + p) ha hb)).2
  have hper := hf.periodic a p hp
  rw [dist_comm (f (a + p)) (f a)] at hper
  linarith

/-- A separated pair retains the response gap minus the two rounding errors. -/
theorem rounded_separation (P : AddSubgroup (RealPoint ι)) (f : RealPoint ι → E)
    {ε r γ : ℝ} (hf : ApproximatelyHides P f ε r γ)
    (L : ℝ≥0) (hL : LipschitzWith L f) (h : ℝ) (x y : CyclicGrid ι q)
    (a b : RealPoint ι) (hs : ∀ p ∈ P, r ≤ dist (a + p) b)
    (ha : dist a (gridPoint h x) ≤ h) (hb : dist b (gridPoint h y) ≤ h) :
    γ - 2 * (L : ℝ) * h ≤ dist (f (gridPoint h x)) (f (gridPoint h y)) := by
  have he := (abs_le.mp (rounded_response_distance f L hL h x y a b ha hb)).1
  have hg := hf.separated a b hs
  linarith

variable [NeZero q]

/-- The character of a grid point at a dual label, with the negative Fourier sign. -/
noncomputable def dualPhase (k x : CyclicGrid ι q) : ℂ :=
  ∏ i, ZMod.stdAddChar (-(k i * x i))

/-- Dual phases multiply under addition of grid shifts. -/
theorem dual_phase_add (k x y : CyclicGrid ι q) :
    dualPhase k (x + y) = dualPhase k x * dualPhase k y := by
  simp only [dualPhase, Pi.add_apply, mul_add, neg_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- Every phase in the finite dual is of unit modulus. -/
theorem dual_phase_norm (k x : CyclicGrid ι q) : ‖dualPhase k x‖ = 1 := by
  simp [dualPhase, norm_prod, AddChar.norm_apply]

variable [DecidableEq ι]

/-- Summing over the dual grid cancels every nonzero displacement. -/
theorem sum_dual_phase (x : CyclicGrid ι q) :
    (∑ k : CyclicGrid ι q, dualPhase k x) =
      if x = 0 then (Fintype.card (CyclicGrid ι q) : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst x
    simp [dualPhase, nsmul_eq_mul]
  · have hex : ∃ i, x i ≠ 0 := by
      by_contra! hn
      exact hx (funext hn)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∑ k : CyclicGrid ι q, dualPhase k x) =
        ∏ j, ∑ a : ZMod q, ZMod.stdAddChar (-(a * x j)) :=
      (Fintype.prod_sum (fun j (a : ZMod q) => ZMod.stdAddChar (-(a * x j)))).symm
    have hzero : (∑ a : ZMod q, ZMod.stdAddChar (-(a * x i))) = 0 := by
      simpa only [mul_neg, neg_eq_zero, ite_eq_right hi, Nat.cast_zero] using
        (AddChar.sum_mulShift (-(x i)) (ZMod.isPrimitive_stdAddChar q))
    rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i) hzero, ite_eq_right hx]

omit [DecidableEq ι] in
/-- Multiplying one dual phase by the conjugate of another gives the
phase of their displacement. -/
theorem dual_phase_mul_conj (k x y : CyclicGrid ι q) :
    dualPhase k x * conj (dualPhase k y) = dualPhase k (x - y) := by
  have he := dual_phase_add k (x - y) y
  rw [sub_add_cancel] at he
  rw [he, mul_assoc, Complex.mul_conj', dual_phase_norm, Complex.ofReal_one, one_pow, mul_one]

/-- The averaged Fourier coefficient is the amplitude of a finite grid whose
input amplitudes are scaled by the inverse square root of its cardinality. -/
noncomputable def fourierBin (f : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q) : ℂ :=
  (∑ x, dualPhase k x * f x) / (Fintype.card (CyclicGrid ι q) : ℂ)

/-- The squared modulus of the Fourier bin is its Born weight. -/
noncomputable def binWeight (f : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q) : ℝ :=
  ‖fourierBin f k‖ ^ 2

/-- Expand the squared bin weight into pairs of grid positions. -/
private theorem bin_weight_cross_terms (f : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q) :
    (binWeight f k : ℂ) =
      (∑ x, ∑ y, dualPhase k (x - y) * (f x * conj (f y))) /
        (Fintype.card (CyclicGrid ι q) : ℂ) ^ 2 := by
  rw [binWeight, Complex.ofReal_pow, ← Complex.mul_conj', fourierBin]
  simp only [map_div₀, map_natCast, map_sum, map_mul, div_mul_div_comm, ← pow_two]
  congr 1
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← dual_phase_mul_conj]
  ring

/-- The measured Fourier weights sum to the mean input energy. Thus when the
uniformly scaled input is normalized they give a probability distribution. -/
theorem sum_bin_weight (f : CyclicGrid ι q → ℂ) :
    (∑ k, binWeight f k) = (∑ x, ‖f x‖ ^ 2) / Fintype.card (CyclicGrid ι q) := by
  let N : ℂ := Fintype.card (CyclicGrid ι q)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (∑ k, ∑ x, ∑ y, dualPhase k (x - y) * (f x * conj (f y))) =
      N * ∑ x, f x * conj (f x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_dual_phase, sub_eq_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, N]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, bin_weight_cross_terms, ← Finset.sum_div, hsum,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj']
  change (N * ∑ x, f x * conj (f x)) / N ^ 2 = (∑ x, f x * conj (f x)) / N
  rw [pow_two, mul_div_mul_left _ _ hN]

/-- Subtracting two sampled signals subtracts their Fourier coefficients. -/
theorem fourier_bin_sub (f g : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q) :
    fourierBin (fun x => f x - g x) k = fourierBin f k - fourierBin g k := by
  simp only [fourierBin, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- A uniform error in the input data bounds the error of every Fourier bin
with the same constant. -/
theorem fourier_bin_error (f g : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q)
    (δ : ℝ) (hδ : ∀ x, ‖f x - g x‖ ≤ δ) :
    ‖fourierBin f k - fourierBin g k‖ ≤ δ := by
  have hcount : (0 : ℝ) < Fintype.card (CyclicGrid ι q) := Nat.cast_pos.mpr Fintype.card_pos
  unfold fourierBin
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hcount).2
  calc
    _ ≤ ∑ x, ‖dualPhase k x * f x - dualPhase k x * g x‖ := norm_sum_le _ _
    _ ≤ ∑ _x : CyclicGrid ι q, δ := by
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_sub, norm_mul, dual_phase_norm, one_mul]
      exact hδ x
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- The difference between squared Fourier weights is controlled by the bin error
times the sum of the two bin moduli. -/
theorem bin_weight_difference (f g : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q) :
    |binWeight f k - binWeight g k| ≤
      ‖fourierBin f k - fourierBin g k‖ * (‖fourierBin f k‖ + ‖fourierBin g k‖) := by
  have hs : 0 ≤ ‖fourierBin f k‖ + ‖fourierBin g k‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  unfold binWeight
  rw [sq_sub_sq, abs_mul, abs_of_nonneg hs, mul_comm ‖fourierBin f k - fourierBin g k‖]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hs

/-- A uniform data error gives a binwise error in the squared Fourier weights. -/
theorem bin_weight_error (f g : CyclicGrid ι q → ℂ) (k : CyclicGrid ι q)
    (δ : ℝ) (hδ : ∀ x, ‖f x - g x‖ ≤ δ) :
    |binWeight f k - binWeight g k| ≤
      δ * (‖fourierBin f k‖ + ‖fourierBin g k‖) :=
  (bin_weight_difference f g k).trans (mul_le_mul_of_nonneg_right
    (fourier_bin_error f g k δ hδ) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- For normalized input signals, the total variation distance of the two Fourier
sampling laws is at most their uniform sample error. -/
theorem sampling_total_variation_le (f g : CyclicGrid ι q → ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hclose : ∀ x, ‖f x - g x‖ ≤ δ)
    (hf : (∑ x, ‖f x‖ ^ 2) / Fintype.card (CyclicGrid ι q) = 1)
    (hg : (∑ x, ‖g x‖ ^ 2) / Fintype.card (CyclicGrid ι q) = 1) :
    (1 / 2) * ∑ k, |binWeight f k - binWeight g k| ≤ δ := by
  let a (k : CyclicGrid ι q) := ‖fourierBin f k - fourierBin g k‖
  let b (k : CyclicGrid ι q) := ‖fourierBin f k‖ + ‖fourierBin g k‖
  have hcount : (0 : ℝ) < Fintype.card (CyclicGrid ι q) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : (∑ k, a k ^ 2) ≤ δ ^ 2 := by
    calc
      _ = ∑ k, binWeight (fun x => f x - g x) k := by simp only [a, binWeight, fourier_bin_sub]
      _ = (∑ x, ‖f x - g x‖ ^ 2) / Fintype.card (CyclicGrid ι q) := sum_bin_weight _
      _ ≤ _ := by
        apply (div_le_iff₀ hcount).2
        calc
          _ ≤ ∑ _x : CyclicGrid ι q, δ ^ 2 := Finset.sum_le_sum fun x _ =>
            (sq_le_sq₀ (norm_nonneg _) hδ).mpr (hclose x)
          _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hb : (∑ k, b k ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ k, 2 * (binWeight f k + binWeight g k) := by
        apply Finset.sum_le_sum
        intro k _
        dsimp [b, binWeight]
        nlinarith [sq_nonneg (‖fourierBin f k‖ - ‖fourierBin g k‖)]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_bin_weight, sum_bin_weight, hf, hg]
        norm_num
  have hab : (∑ k, a k * b k) ≤ 2 * δ := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)).mp
    calc
      _ ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      _ ≤ δ ^ 2 * 4 := mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hsum : (∑ k, |binWeight f k - binWeight g k|) ≤ ∑ k, a k * b k :=
    Finset.sum_le_sum fun k _ => bin_weight_difference f g k
  linarith

/-- Comparing arbitrary in-cell samples with the grid representatives transports the
Lipschitz mesh error to each dual coefficient and each measured weight. -/
theorem cell_fourier_quantization (f : RealPoint ι → ℂ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (h : ℝ) (hh : 0 ≤ h) (sample : CyclicGrid ι q → RealPoint ι)
    (hs : ∀ x i, 0 ≤ sample x i - gridPoint h x i ∧ sample x i - gridPoint h x i ≤ h)
    (k : CyclicGrid ι q) :
    ‖fourierBin (f ∘ sample) k - fourierBin (f ∘ gridPoint h) k‖ ≤ L * h ∧
    |binWeight (f ∘ sample) k - binWeight (f ∘ gridPoint h) k| ≤
      L * h * (‖fourierBin (f ∘ sample) k‖ + ‖fourierBin (f ∘ gridPoint h) k‖) := by
  have he (x : CyclicGrid ι q) : ‖f (sample x) - f (gridPoint h x)‖ ≤ L * h := by
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (cell_dist_le h hh x _ (hs x)) L.coe_nonneg)
  exact ⟨fourier_bin_error _ _ k _ he, bin_weight_error _ _ k _ he⟩

/-- If both preparations are normalized, cell quantization changes the full Fourier
sampling law in total variation by at most the Lipschitz mesh error. -/
theorem cell_sampling_total_variation_le (f : RealPoint ι → ℂ) (L : ℝ≥0)
    (hf : LipschitzWith L f) (h : ℝ) (hh : 0 ≤ h) (sample : CyclicGrid ι q → RealPoint ι)
    (hs : ∀ x i, 0 ≤ sample x i - gridPoint h x i ∧ sample x i - gridPoint h x i ≤ h)
    (hSample : (∑ x, ‖f (sample x)‖ ^ 2) / Fintype.card (CyclicGrid ι q) = 1)
    (hGrid : (∑ x : CyclicGrid ι q, ‖f (gridPoint h x)‖ ^ 2) /
      Fintype.card (CyclicGrid ι q) = 1) :
    (1 / 2) * ∑ k, |binWeight (f ∘ sample) k - binWeight (f ∘ gridPoint h) k| ≤ L * h := by
  refine sampling_total_variation_le _ _ _ (mul_nonneg L.coe_nonneg hh) ?_ hSample hGrid
  intro x
  change ‖f (sample x) - f (gridPoint h x)‖ ≤ L * h
  rw [← dist_eq_norm]
  exact (hf.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (cell_dist_le h hh x _ (hs x)) L.coe_nonneg)

/-- Translation reindexes the finite lattice sum with the corresponding dual phase. -/
theorem fourier_bin_translation (f : CyclicGrid ι q → ℂ) (k p : CyclicGrid ι q) :
    dualPhase k p * fourierBin (fun x => f (x + p)) k = fourierBin f k := by
  unfold fourierBin
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  calc
    _ = ∑ x, dualPhase k (x + p) * f (x + p) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [dual_phase_add]
      ring
    _ = _ := Fintype.sum_equiv (Equiv.addRight p) _ _ (fun _ => rfl)

/-- Approximate invariance under a grid shift bounds Fourier leakage according to
the bin's phase discrepancy from the annihilator of the shift. -/
theorem shift_fourier_leakage (f : CyclicGrid ι q → ℂ) (k p : CyclicGrid ι q)
    (δ : ℝ) (hδ : ∀ x, ‖f x - f (x + p)‖ ≤ δ) :
    ‖dualPhase k p - 1‖ * ‖fourierBin f k‖ ≤ δ := by
  have he : (dualPhase k p - 1) * fourierBin f k =
      dualPhase k p * (fourierBin f k - fourierBin (fun x => f (x + p)) k) := by
    rw [sub_mul, mul_sub, one_mul, fourier_bin_translation]
  rw [← norm_mul, he, norm_mul, dual_phase_norm, one_mul]
  exact fourier_bin_error f (fun x => f (x + p)) k δ hδ

/-- A wrapped shift whose lifted displacement always belongs to the real period
subgroup inherits the Fourier leakage bound from the real-space promise. -/
theorem real_period_fourier_leakage (P : AddSubgroup (RealPoint ι)) (f : RealPoint ι → ℂ)
    {ε r γ : ℝ} (hf : ApproximatelyHides P f ε r γ) (h : ℝ) (k p : CyclicGrid ι q)
    (hp : ∀ x, gridPoint h (x + p) - gridPoint h x ∈ P) :
    ‖dualPhase k p - 1‖ * ‖fourierBin (f ∘ gridPoint h) k‖ ≤ ε := by
  apply shift_fourier_leakage
  intro x
  change ‖f (gridPoint h x) - f (gridPoint h (x + p))‖ ≤ ε
  rw [← dist_eq_norm, dist_comm]
  have he := hf.periodic (gridPoint h x) _ (hp x)
  rwa [add_comm, sub_add_cancel] at he

/-- Exact grid periods exclude every label whose character is nontrivial on the shift. -/
theorem exact_grid_period_bin_zero (f : CyclicGrid ι q → ℂ) (k p : CyclicGrid ι q)
    (hp : ∀ x, f (x + p) = f x) (hk : dualPhase k p ≠ 1) : fourierBin f k = 0 := by
  have he := shift_fourier_leakage f k p 0 (fun x => by rw [hp x, sub_self, norm_zero])
  have hz := le_antisymm he (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (fun hn => hk (sub_eq_zero.mp (norm_eq_zero.mp hn))))

end Qatlib.Concepts.HspRecovery.ContinuousHspGrid
