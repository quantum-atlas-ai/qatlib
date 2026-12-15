/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Algebra.FormalLie.BchSeries.HomogeneousBch
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Evaluation in complete filtered algebras

A descending multiplicative filtration by rational submodules gives the neighborhood
basis at zero. In a Hausdorff complete algebra with this topology, a series whose
coefficients lie in the corresponding filtration pieces can be evaluated at the
formal parameter one. The resulting sum preserves the Cauchy product. For inputs
in the first filtration piece, this specializes the homogeneous BCH identity to
convergent sums in the filtration topology.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Qatlib.Foundations.FormalLie.BchSeries

open Filter
open scoped BigOperators Topology

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- A multiplicative, descending filtration of a rational algebra whose pieces form a
neighborhood basis at zero. -/
structure DegreeFiltration (A : Type*) [Ring A] [Algebra ℚ A] [TopologicalSpace A] where
  /-- Filtration pieces, closed under addition and rational scalar multiplication. -/
  piece : ℕ → Submodule ℚ A
  /-- The pieces decrease as the degree increases. -/
  antitone : Antitone piece
  /-- The zeroth piece contains the unit. -/
  one_mem : (1 : A) ∈ piece 0
  /-- Multiplication adds filtration degrees. -/
  mul_mem : ∀ {i j : ℕ} {a b : A}, a ∈ piece i → b ∈ piece j → a * b ∈ piece (i + j)
  /-- The pieces generate the given topology at zero. -/
  basis : (𝓝 (0 : A)).HasBasis (fun _ : ℕ => True) (fun n => (piece n : Set A))

namespace DegreeFiltration

variable [UniformSpace A] (F : DegreeFiltration A)

/-- The degree condition for evaluation at one in the filtration topology. -/
def IsFiltered (f : PowerSeries A) : Prop := ∀ n, PowerSeries.coeff n f ∈ F.piece n

/-- The unit series satisfies the degree condition. -/
theorem isFiltered_one : F.IsFiltered (1 : PowerSeries A) := by
  intro n
  cases n with
  | zero => simpa [PowerSeries.coeff_one] using F.one_mem
  | succ n => simp [PowerSeries.coeff_one]

/-- Subtraction preserves the degree condition. -/
theorem IsFiltered.sub {f g : PowerSeries A} (hf : F.IsFiltered f) (hg : F.IsFiltered g) :
    F.IsFiltered (f - g) := fun n => by
  rw [map_sub]
  exact (F.piece n).sub_mem (hf n) (hg n)

/-- The finite Cauchy product preserves the degree condition. -/
theorem IsFiltered.mul {f g : PowerSeries A} (hf : F.IsFiltered f) (hg : F.IsFiltered g) :
    F.IsFiltered (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  apply (F.piece n).sum_mem
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp]
  exact F.mul_mem (hf p.1) (hg p.2)

/-- Powers preserve the degree condition. -/
theorem IsFiltered.pow {f : PowerSeries A} (hf : F.IsFiltered f) (k : ℕ) : F.IsFiltered (f ^ k) := by
  induction k with
  | zero => simpa using F.isFiltered_one
  | succ k ih => simpa only [pow_succ] using ih.mul F hf

/-- The powers of a first-filtration-piece element have their indicated degree. -/
theorem pow_mem_piece {a : A} (ha : a ∈ F.piece 1) (k : ℕ) : a ^ k ∈ F.piece k := by
  induction k with
  | zero => simpa using F.one_mem
  | succ k ih =>
      rw [pow_succ]
      exact F.mul_mem ih ha

/-- A generator exponential belongs to the filtered series whenever its generator has
positive filtration degree. -/
theorem isFiltered_generatorExp {a : A} (ha : a ∈ F.piece 1) : F.IsFiltered (generatorExp a) := by
  intro n
  rw [coeff_generatorExp]
  exact (F.piece n).smul_mem _ (F.pow_mem_piece ha n)

variable [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T2Space A]

omit [T2Space A] in
/-- Terms of increasing filtration degree are unconditionally summable. -/
theorem summable_of_mem_piece {a : ℕ → A} (ha : ∀ n, a n ∈ F.piece n) : Summable a := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, F.basis.tendsto_right_iff]
  intro n _
  exact (eventually_ge_atTop n).mono fun k hk => F.antitone hk (ha k)

/-- Evaluation at one by summing the homogeneous coefficients in the filtration topology. -/
def evaluate (f : PowerSeries A) : A := ∑' n, PowerSeries.coeff n f

/-- Evaluation of filtered series preserves multiplication. -/
theorem evaluate_mul {f g : PowerSeries A} (hf : F.IsFiltered f) (hg : F.IsFiltered g) :
    evaluate (f * g) = evaluate f * evaluate g := by
  have hf' : Summable (fun n => PowerSeries.coeff n f) := F.summable_of_mem_piece (fun n => hf n)
  have hg' : Summable (fun n => PowerSeries.coeff n g) := F.summable_of_mem_piece (fun n => hg n)
  have hfg : Summable (fun p : ℕ × ℕ => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) :=
    hf'.mul_of_nonarchimedean hg'
  simp only [evaluate, PowerSeries.coeff_mul]
  exact (hf'.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg' hfg).symm

omit [Algebra ℚ A] [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T2Space A] in
/-- Evaluation of the unit series gives the unit of the coefficient algebra. -/
@[simp] theorem evaluate_one : evaluate (1 : PowerSeries A) = 1 := by
  rw [evaluate, tsum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro n hn
    simp [PowerSeries.coeff_one, hn]

/-- Evaluation preserves subtraction of filtered series. -/
theorem evaluate_sub {f g : PowerSeries A} (hf : F.IsFiltered f) (hg : F.IsFiltered g) :
    evaluate (f - g) = evaluate f - evaluate g := by
  simp only [evaluate, map_sub]
  exact (F.summable_of_mem_piece hf).tsum_sub (F.summable_of_mem_piece hg)

/-- Evaluation of a power gives the corresponding power of the evaluation. -/
theorem evaluate_pow {f : PowerSeries A} (hf : F.IsFiltered f) (k : ℕ) :
    evaluate (f ^ k) = evaluate f ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, F.evaluate_mul (hf.pow F k) hf, ih, pow_succ]

/-- Finite coefficientwise power sums can be evaluated by summing the powers after
evaluation. Vanishing below the power degree makes the two-index sum summable. -/
private theorem evaluate_weighted_powers (c : ℕ → ℚ) {f : PowerSeries A}
    (hf : F.IsFiltered f) (h₀ : f.constantCoeff = 0) :
    evaluate (PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1),
      c k • PowerSeries.coeff n (f ^ k)) = ∑' k, c k • evaluate f ^ k := by
  let d := fun k n : ℕ => c k • PowerSeries.coeff n (f ^ k)
  have hd (k n : ℕ) : d k n ∈ F.piece n := (F.piece n).smul_mem _ (hf.pow F k n)
  have hz {k n : ℕ} (h : n < k) : d k n = 0 := by
    simp [d, coeff_pow_of_lt f h₀ h]
  have hsum : Summable (fun p : ℕ × ℕ => d p.1 p.2) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [F.basis.tendsto_right_iff]
    intro N _
    filter_upwards [(Finset.range N ×ˢ Finset.range N).eventually_cofinite_notMem] with p hp
    by_cases h : N ≤ p.2
    · exact F.antitone h (hd p.1 p.2)
    · have hk : N ≤ p.1 := by
        simpa [Finset.mem_product, Finset.mem_range, Nat.lt_of_not_ge h] using hp
      rw [hz (by omega : p.2 < p.1)]
      exact (F.piece N).zero_mem
  have hrow (n : ℕ) : ∑' k, d k n = ∑ k ∈ Finset.range (n + 1), d k n :=
    tsum_eq_sum fun k hk => hz (by simpa using hk)
  have hr (n : ℕ) : Summable (fun k => d k n) := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
    exact hz (by simpa using hk)
  simp only [evaluate, PowerSeries.coeff_mk]
  change (∑' n, ∑ k ∈ Finset.range (n + 1), d k n) = _
  simp_rw [← hrow]
  have hswap : Summable (fun p : ℕ × ℕ => d p.2 p.1) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum
  have hcomm : (∑' p : ℕ × ℕ, d p.2 p.1) = ∑' p : ℕ × ℕ, d p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p => d p.1 p.2)
  rw [← hswap.tsum_prod' hr, hcomm,
    hsum.tsum_prod' (fun k => F.summable_of_mem_piece (hd k))]
  apply tsum_congr
  intro k
  have hpow := F.summable_of_mem_piece (hf.pow F k)
  change (∑' n, c k • PowerSeries.coeff n (f ^ k)) = _
  calc
    _ = c k • evaluate (f ^ k) := by
      simpa only [Algebra.smul_def, evaluate] using
        (hpow.hasSum.mul_left (algebraMap ℚ A (c k))).tsum_eq
    _ = _ := by rw [F.evaluate_pow hf k, evaluate]

/-- Exponential evaluated directly by the powers of its argument in the filtration topology. -/
def filteredExp (a : A) : A := ∑' k : ℕ, (k.factorial : ℚ)⁻¹ • a ^ k

/-- Coefficients of the formal logarithm of `1 + t`, including its zero constant term. -/
def logWeight (k : ℕ) : ℚ := if k = 0 then 0 else (-1 : ℚ) ^ (k - 1) / k

/-- Logarithm expanded at one in the filtration topology. -/
def filteredLog (a : A) : A := ∑' k : ℕ, logWeight k • (a - 1) ^ k

/-- The exponential of a filtered positive-order series evaluates to the filtered exponential. -/
theorem evaluate_formalExp {f : PowerSeries A} (hf : F.IsFiltered f) (h₀ : f.constantCoeff = 0) :
    evaluate (formalExp f) = filteredExp (evaluate f) :=
  F.evaluate_weighted_powers _ hf h₀

omit [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T2Space A] in
/-- The filtered exponential of a generator is the sum of its homogeneous exponential. -/
theorem evaluate_generatorExp (a : A) : evaluate (generatorExp a) = filteredExp a := by
  simp only [evaluate, filteredExp, coeff_generatorExp]

/-- The logarithm of a filtered series with unit constant term evaluates to its filtered
logarithm. -/
theorem evaluate_formalLog {f : PowerSeries A} (hf : F.IsFiltered f) (h₁ : f.constantCoeff = 1) :
    evaluate (formalLog f) = filteredLog (evaluate f) := by
  have he : formalLog f = PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1),
      logWeight k • PowerSeries.coeff n ((f - 1) ^ k)) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_formalLog, PowerSeries.coeff_mk, Finset.sum_range_succ']
    simp [logWeight, Nat.cast_succ]
  rw [he, F.evaluate_weighted_powers logWeight (hf.sub F F.isFiltered_one) (by simp [h₁]),
    F.evaluate_sub hf F.isFiltered_one, evaluate_one, filteredLog]

omit [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T2Space A] in
/-- The BCH term of degree `n` lies in the `n`th filtration piece. -/
theorem isFiltered_bch {x y : A} (hx : x ∈ F.piece 1) (hy : y ∈ F.piece 1) :
    F.IsFiltered (bch x y) := by
  have hprod := (F.isFiltered_generatorExp hx).mul F (F.isFiltered_generatorExp hy)
  have hred := hprod.sub F F.isFiltered_one
  rw [bch_eq_formal_log]
  intro n
  rw [coeff_formalLog]
  apply (F.piece n).sum_mem
  intro k _
  exact (F.piece n).smul_mem _ (hred.pow F (k + 1) n)

/-- The homogeneous BCH series sums to an element whose filtered exponential is the ordered
product of the two filtered exponentials. -/
theorem filtered_exp_bch {x y : A} (hx : x ∈ F.piece 1) (hy : y ∈ F.piece 1) :
    filteredExp (evaluate (bch x y)) = filteredExp x * filteredExp y := by
  rw [← F.evaluate_formalExp (F.isFiltered_bch hx hy) (constantCoeff_bch x y), formal_exp_bch,
    F.evaluate_mul (F.isFiltered_generatorExp hx) (F.isFiltered_generatorExp hy),
    evaluate_generatorExp, evaluate_generatorExp]

/-- In the filtered algebra the sum of the homogeneous BCH coefficients is the logarithm of
the ordered exponential product. -/
theorem evaluate_bch_eq_filtered_log {x y : A} (hx : x ∈ F.piece 1) (hy : y ∈ F.piece 1) :
    evaluate (bch x y) = filteredLog (filteredExp x * filteredExp y) := by
  have hx' := F.isFiltered_generatorExp hx
  have hy' := F.isFiltered_generatorExp hy
  rw [bch_eq_formal_log, F.evaluate_formalLog (hx'.mul F hy') (by simp), F.evaluate_mul hx' hy',
    evaluate_generatorExp, evaluate_generatorExp]

end DegreeFiltration
end Qatlib.Foundations.FormalLie.BchSeries
