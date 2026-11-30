/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fiber multiplicities and one-copy discrimination

For [Morales2026], Lemma 25, Theorem 40 and Proposition 41, the reduced state is block
diagonal in the Fourier label. Each block uses the orthonormal basis of normalized
fiber sums, extended by zero coordinates for empty fibers. We compute the Born trace of
the paper's explicit effects and bound it using injectivity on consecutive prime-length
intervals. The computation starts with the reduced matrices of Appendix B.

[arXiv:2608.05321v1](https://arxiv.org/abs/2608.05321v1)
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace Qatlib.Papers.SemidirectHSP26.MainResults.BlockMeasurement

variable {N p L : ℕ}

/-- The truncated geometric sum of the action multiplier. -/
def actionSum (ν : (ZMod N)ˣ) (b : ℕ) : ZMod N :=
  ∑ j ∈ range b, (ν : ZMod N) ^ j

/-- For a nontrivial multiplier of prime-power order, the geometric sums on any
consecutive interval of length `p` are pairwise distinct. -/
theorem action_sum_injective_interval (ν : (ZMod N)ˣ) (hp : p.Prime)
    (hν : ν ≠ 1) {k : ℕ} (hpow : ν ^ (p ^ k) = 1) (a : ℕ) :
    Function.Injective (fun r : Fin p => actionSum ν (a + r.val)) := by
  have hdvd : p ∣ orderOf ν := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
    cases j with
    | zero => exact (hν (orderOf_eq_one_iff.mp (by simpa using hj))).elim
    | succ j => rw [hj, pow_succ]; exact dvd_mul_left p (p ^ j)
  have hlt (r s : Fin p) (h : r.val < s.val)
      (he : actionSum ν (a + r.val) = actionSum ν (a + s.val)) : False := by
    have heMul := congrArg (fun z : ZMod N => z * ((ν : ZMod N) - 1)) he
    have he' : ν ^ (a + r.val) = ν ^ (a + s.val) := by
      apply Units.val_inj.mp
      simp only [actionSum, geom_sum_mul, sub_left_inj] at heMul
      simpa only [Units.val_pow_eq_pow_val] using heMul
    have hsplit : a + s.val = (a + r.val) + (s.val - r.val) := by omega
    rw [hsplit, pow_add ν (a + r.val) (s.val - r.val)] at he'
    have hone : ν ^ (s.val - r.val) = 1 := by
      apply mul_left_cancel (a := ν ^ (a + r.val))
      simpa only [mul_one] using he'.symm
    have hdiv := hdvd.trans (orderOf_dvd_of_pow_eq_one hone)
    have hle := Nat.le_of_dvd (by omega : 0 < s.val - r.val) hdiv
    omega
  intro r s he
  rcases lt_trichotomy r.val s.val with h | h | h
  · exact (hlt r s h he).elim
  · exact Fin.ext h
  · exact (hlt s r h he.symm).elim

/-- The first `p` geometric sums give exactly `p` distinct hidden-shift labels. -/
theorem card_action_sum_labels (ν : (ZMod N)ˣ) (hp : p.Prime)
    (hν : ν ≠ 1) {k : ℕ} (hpow : ν ^ (p ^ k) = 1) :
    #((univ : Finset (Fin p)).image (fun r => actionSum ν r.val)) = p := by
  rw [card_image_of_injective _ (by simpa using action_sum_injective_interval ν hp hν hpow 0)]
  simp

/-- The number of exponents in `L` consecutive `p`-element blocks that give the
Fourier value `w` at frequency `x`. -/
def multiplicity (L p : ℕ) (ν : (ZMod N)ˣ) (x w : ZMod N) : ℕ :=
  #{b : Fin L × Fin p | x * actionSum ν (p * b.1.val + b.2.val) = w}

/-- Each block contributes at most one preimage of a fixed value at a unit frequency. -/
theorem multiplicity_le_blocks (ν x : (ZMod N)ˣ) (hp : p.Prime) (hν : ν ≠ 1)
    {k : ℕ} (hpow : ν ^ (p ^ k) = 1) (L : ℕ) (w : ZMod N) :
    multiplicity L p ν x w ≤ L := by
  unfold multiplicity
  calc
    _ ≤ #(univ : Finset (Fin L)) := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      rintro ⟨i, r⟩ hr ⟨j, s⟩ hs hij
      change i = j at hij
      subst j
      have he := (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
      have he' := congrArg (fun z : ZMod N => (↑x⁻¹ : ZMod N) * z) he
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at he'
      exact congrArg (Prod.mk i) (action_sum_injective_interval ν hp hν hpow (p * i.val) he')
    _ = L := by simp

/-- The reduced density matrix at one Fourier label, including its weight in the
full state. The entries are indexed by normalized fiber sums. -/
noncomputable def densityBlock [NeZero N] (L p : ℕ) (ν : (ZMod N)ˣ)
    (x d : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun w v => ((N : ℂ) * (L : ℂ) * (p : ℂ))⁻¹ *
    (Real.sqrt (multiplicity L p ν x w) : ℂ) * (Real.sqrt (multiplicity L p ν x v) : ℂ) *
    ZMod.stdAddChar (d * (w - v))

/-- The explicit pretty-good measurement effect on the same Fourier block,
extended by zero on empty fibers. -/
noncomputable def effectBlock [NeZero N] (L p : ℕ) (ν : (ZMod N)ˣ)
    (x d : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun w v => if multiplicity L p ν x w = 0 ∨ multiplicity L p ν x v = 0 then 0
    else (N : ℂ)⁻¹ * ZMod.stdAddChar (d * (w - v))

/-- The unweighted sum of the density blocks over the hidden labels is diagonal,
with eigenvalues equal to the fiber multiplicities divided by the exponent count. -/
theorem sum_density_blocks [NeZero N] (L p : ℕ) (ν : (ZMod N)ˣ) (x : ZMod N) :
    ∑ d : ZMod N, densityBlock L p ν x d =
      Matrix.diagonal (fun w => (multiplicity L p ν x w : ℂ) / ((L : ℂ) * p)) := by
  classical
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext w v : 1
  simp only [Matrix.sum_apply, densityBlock, ← Finset.mul_sum]
  rw [show (∑ d : ZMod N, ZMod.stdAddChar (d * (w - v))) =
      if w = v then (N : ℂ) else 0 by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
    simp [sub_eq_zero, ZMod.card]]
  by_cases h : w = v
  · subst v
    simp only [ite_true, Matrix.diagonal_apply_eq]
    let root : ℝ := Real.sqrt (multiplicity L p ν x w)
    have hroot : (root : ℂ) * (root : ℂ) = (multiplicity L p ν x w : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    calc
      _ = ((L : ℂ) * p)⁻¹ * ((N : ℂ)⁻¹ * N) * ((root : ℂ) * (root : ℂ)) := by
        simp only [mul_inv_rev]
        ring
      _ = _ := by rw [inv_mul_cancel₀ hN, hroot, mul_one, div_eq_mul_inv, mul_comm]
  · simp [h]

/-- The real Born trace for the matching effect, summed over the Fourier blocks. -/
noncomputable def successTrace [NeZero N] (L p : ℕ) (ν : (ZMod N)ˣ) (d : ZMod N) : ℝ :=
  ∑ x : ZMod N, (Matrix.trace (effectBlock L p ν x d * densityBlock L p ν x d)).re

/-- The two phases cancel in each matching summand of the Born trace. -/
private theorem trace_summand [NeZero N] (L p : ℕ) (ν : (ZMod N)ˣ) (x d w v : ZMod N) :
    effectBlock L p ν x d w v * densityBlock L p ν x d v w =
      ((N : ℂ)⁻¹ * ((N : ℂ) * L * p)⁻¹) *
        (Real.sqrt (multiplicity L p ν x w) : ℂ) * (Real.sqrt (multiplicity L p ν x v) : ℂ) := by
  by_cases h : multiplicity L p ν x w = 0 ∨ multiplicity L p ν x v = 0
  · rcases h with h | h <;> simp [effectBlock, h]
  · have hphase : ZMod.stdAddChar (d * (w - v)) * ZMod.stdAddChar (d * (v - w)) = 1 := by
      rw [← AddChar.map_add_eq_mul, ← mul_add, show (w - v) + (v - w) = 0 by ring,
        mul_zero, AddChar.map_zero_eq_one]
    simp only [effectBlock, ite_eq_right h, densityBlock]
    linear_combination ((N : ℂ)⁻¹ * ((N : ℂ) * L * p)⁻¹ *
      (Real.sqrt (multiplicity L p ν x w) : ℂ) * (Real.sqrt (multiplicity L p ν x v) : ℂ)) * hphase

/-- The exact one-copy success trace is a sum of squared block amplitudes. In
particular, it is independent of the hidden label `d`. -/
theorem success_trace_eq [NeZero N] (L p : ℕ) (ν : (ZMod N)ˣ) (d : ZMod N) :
    successTrace L p ν d =
      (∑ x : ZMod N, (∑ w : ZMod N, Real.sqrt (multiplicity L p ν x w)) ^ 2) /
        ((N : ℝ) ^ 2 * L * p) := by
  unfold successTrace
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, trace_summand]
  rw [pow_two, Finset.sum_mul_sum]
  simp only [Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    Complex.ofReal_re]
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  ring

/-- The squared root-multiplicity sum at a unit frequency is at least the
number of exponents times the block length. -/
private theorem block_weight_le [NeZero N] (ν x : (ZMod N)ˣ) (hp : p.Prime)
    (hν : ν ≠ 1) {k : ℕ} (hpow : ν ^ (p ^ k) = 1) (hL : 0 < L) :
    (L : ℝ) * p ^ 2 ≤ (∑ w : ZMod N, Real.sqrt (multiplicity L p ν x w)) ^ 2 := by
  let η : ZMod N → ℕ := multiplicity L p ν x
  have htotal : ∑ w : ZMod N, η w = L * p := by
    rw [← Fintype.card_fin L, ← Fintype.card_fin p, ← Fintype.card_prod]
    exact (card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := fun b : Fin L × Fin p => (x : ZMod N) * actionSum ν (p * b.1.val + b.2.val))
      (fun _ _ => mem_univ _)).symm.trans (card_univ)
  have hsum : (L : ℝ) * p ≤ Real.sqrt L * ∑ w : ZMod N, Real.sqrt (η w) := by
    have hcast : (∑ w : ZMod N, (η w : ℝ)) = (L : ℝ) * p := by exact_mod_cast htotal
    rw [← hcast, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    calc
      (η w : ℝ) = Real.sqrt (η w) * Real.sqrt (η w) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt L * Real.sqrt (η w) := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast multiplicity_le_blocks ν x hp hν hpow L w))
        (Real.sqrt_nonneg _)
  have hsquare := mul_self_le_mul_self (by positivity : 0 ≤ (L : ℝ) * p) hsum
  rw [← sq, ← sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsquare
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply le_of_mul_le_mul_left ?_ hL'
  nlinarith only [hsquare]

/-- The one-copy Born trace is at least `φ(N) p / N²` uniformly over the hidden
label, even if the action multiplier has order smaller than the exponent range. -/
theorem totient_lower_bound_success_trace [NeZero N] (ν : (ZMod N)ˣ) (hp : p.Prime)
    (hν : ν ≠ 1) {k : ℕ} (hpow : ν ^ (p ^ k) = 1) (hL : 0 < L) :
    ∀ d : ZMod N, (Nat.totient N : ℝ) * p / (N : ℝ) ^ 2 ≤ successTrace L p ν d := by
  intro d
  let units : Finset (ZMod N) := univ.map ⟨Units.val, Units.val_injective⟩
  let weight (x : ZMod N) := (∑ w : ZMod N, Real.sqrt (multiplicity L p ν x w)) ^ 2
  have hcard : #units = Nat.totient N := by simp [units, ZMod.card_units_eq_totient]
  have hsum : (Nat.totient N : ℝ) * ((L : ℝ) * p ^ 2) ≤ ∑ x : ZMod N, weight x := by
    calc
      _ = ∑ _x ∈ units, (L : ℝ) * p ^ 2 := by simp [hcard]
      _ ≤ ∑ x ∈ units, weight x := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
        exact block_weight_le ν u hp hν hpow hL
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [success_trace_eq]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (Nat.totient N : ℝ) * ((L : ℝ) * p ^ 2) := by field_simp
    _ ≤ _ := hsum

end Qatlib.Papers.SemidirectHSP26.MainResults.BlockMeasurement
