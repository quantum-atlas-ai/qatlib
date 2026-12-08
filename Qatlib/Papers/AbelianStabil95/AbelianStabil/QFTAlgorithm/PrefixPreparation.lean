/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.PrefixGates
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# A coherent circuit for a uniform initial interval

[Kitaev1995], Section 5, p. 21. The first qubit determines whether
the suffix is a full binary cube or a shorter initial interval.
Every branch is used coherently. The exact gates below are indexed
by the classical size of the interval.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The zero-frequency Fourier state on the first `q` basis labels. -/
def prefixUniform (n q : ℕ) : QState (PrefixIndex n) :=
  fun x => if x.val < q then (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- The real amplitude of a branch containing `s` of the `q` labels. -/
def prefixWeight (q s : ℕ) : ℝ := Real.sqrt (s : ℝ) / Real.sqrt (q : ℝ)

/-- The actual real rotation whose first column holds the branch weights. -/
def prefixRotation (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), -(b : ℂ); (b : ℂ), (a : ℂ)]

/-- A normalized pair of real weights extends to a unitary qubit rotation. -/
theorem prefix_rotation_unitary (a b : ℝ) (h : a^2+b^2 = 1) :
    prefixRotation a b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hc : (a : ℂ)^2+(b : ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prefixRotation, Matrix.mul_apply, Fin.sum_univ_two, pow_two] at hc ⊢ <;>
    first | exact hc | (rw [add_comm]; simpa only [pow_two] using hc) | ring

/-- The first column of a prefix rotation has the two real weights. -/
theorem prefix_rotation_first (a b : ℝ) (i : Fin 2) :
    prefixRotation a b i 0 = (if i = 0 then a else b : ℝ) := by
  fin_cases i <;> rfl

/-- The two branch weights are normalized whenever the sizes sum to a
positive prefix size. -/
theorem prefix_weight_normalized {q a b : ℕ} (hq : 0 < q) (hs : a+b = q) :
    (prefixWeight q a)^2+(prefixWeight q b)^2 = 1 := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  simp only [prefixWeight, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← add_div, ← Nat.cast_add, hs, div_self hp.ne']

/-- Weighting the state of a nonempty branch gives the exact global
amplitude on every supported label in that branch. -/
theorem prefix_weight_mul_amplitude {q s : ℕ} (hq : 0 < q) (hs : 0 < s) :
    (prefixWeight q s : ℂ) * (((Real.sqrt (s : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  have hq' : (Real.sqrt (q : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hq)
  have hs' : (Real.sqrt (s : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hs)
  unfold prefixWeight
  field_simp

/-- Rotate the first bit from zero and leave the zero suffix in place. -/
theorem prefix_head_zero_slice (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) :
    (fun x => (prefixHeadMatrix n U *ᵥ Ket (0 : PrefixIndex (n+1)))
      (prefixAddress n (b,x))) = U b 0 • Ket (0 : PrefixIndex n) := by
  have h0 (c : Fin 2) (x : PrefixIndex n) :
      prefixAddress n (c,x) = 0 ↔ c = 0 ∧ x = 0 := by
    rw [← prefix_address_zero n, (prefixAddress n).injective.eq_iff, Prod.mk.injEq]
  funext x
  rw [prefix_head_apply, Fin.sum_univ_two]
  change _ = U b 0 * Ket 0 x
  by_cases hx : x = 0 <;> simp [Qatlib.Foundations.PureStateMath.Ket, h0, hx]

/-- The gate word that prepares a full binary cube. -/
def prefixFullWord : (n : ℕ) → List (PrefixGate n)
  | 0 => []
  | n+1 =>
    let a := prefixWeight (2^(n+1)) (2^n)
    let h : a^2+a^2 = 1 := prefix_weight_normalized (by positivity)
      (by rw [pow_succ]; omega)
    PrefixGate.head (prefixRotation a a) (prefix_rotation_unitary a a h) ::
      (prefixFullWord n).map (PrefixGate.suffix none)

/-- For a fixed prefix size, recurse into the only nonfull suffix.
The full suffix uses one addressed rotation per remaining qubit. -/
def prefixPrepareWord : (n : ℕ) → (q : ℕ) → List (PrefixGate n)
  | 0, _ => []
  | n+1, q =>
    if hq : q ≤ 2^n then
      (prefixPrepareWord n q).map (PrefixGate.suffix none)
    else
      let a := prefixWeight q (2^n)
      let b := prefixWeight q (q-2^n)
      let h : a^2+b^2 = 1 := prefix_weight_normalized (q := q) (a := 2^n) (b := q-2^n)
        (Nat.zero_lt_of_lt (Nat.lt_of_not_ge hq)) (by omega)
      PrefixGate.head (prefixRotation a b) (prefix_rotation_unitary a b h) ::
        ((prefixFullWord n).map (PrefixGate.suffix (some 0)) ++
          (prefixPrepareWord n (q-2^n)).map (PrefixGate.suffix (some 1)))

/-- At most one qubit is rotated at each position of a full binary cube. -/
theorem prefix_full_word_length (n : ℕ) : (prefixFullWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixFullWord, ih]

/-- The actual controlled rotation word contains at most a quadratic
number of addressed gates, keeping each gate's prefix controls explicit. -/
theorem prefix_prepare_word_length (n q : ℕ) :
    2*(prefixPrepareWord n q).length ≤ n*(n+1) := by
  induction n generalizing q with
  | zero => simp [prefixPrepareWord]
  | succ n ih =>
    by_cases h : q ≤ 2^n
    · simp only [prefixPrepareWord, dite_eq_left h, List.length_map]
      exact (ih q).trans (by nlinarith)
    · simp only [prefixPrepareWord, dite_eq_right h, List.length_cons, List.length_append,
        List.length_map, prefix_full_word_length]
      have hr := ih (q-2^n)
      nlinarith

/-- Selecting the low branch keeps the suffix's numerical address unchanged. -/
private theorem prefix_zero_value (n : ℕ) (x : PrefixIndex n) :
    (prefixAddress n (0,x)).val = x.val := by simp [prefix_address_value]

/-- Selecting the high branch offsets the suffix's numerical address by the half width. -/
private theorem prefix_one_value (n : ℕ) (x : PrefixIndex n) :
    (prefixAddress n (1,x)).val = x.val + 2^n := by simp [prefix_address_value]

/-- Acting on a zero state leaves all its amplitudes zero. -/
private theorem prefix_run_zero {n : ℕ} (gs : List (PrefixGate n)) :
    prefixRun gs 0 = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [prefixRun, ih]

/-- The probability amplitudes of the full binary cube are exactly uniform. -/
theorem prefix_full_word_correct (n : ℕ) :
    prefixRun (prefixFullWord n) (Ket (0 : PrefixIndex n)) = prefixUniform n (2^n) := by
  induction n with
  | zero =>
    funext x
    have hx : x = 0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    simp [prefixFullWord, prefixRun, prefixUniform, hx, Qatlib.Foundations.PureStateMath.Ket]
  | succ n ih =>
    let N := 2^(n+1)
    let a := prefixWeight N (2^n)
    let R := prefixRotation a a
    let v := prefixHeadMatrix n R *ᵥ Ket (0 : PrefixIndex (n+1))
    funext z
    obtain ⟨⟨b,x⟩,rfl⟩ := (prefixAddress n).surjective z
    change prefixRun ((prefixFullWord n).map (PrefixGate.suffix none)) v (prefixAddress n (b,x)) = _
    have h := congrFun (prefix_run_suffix none (prefixFullWord n) v b) x
    simp only [true_or, ite_true] at h
    rw [h, show (fun y => v (prefixAddress n (b,y))) = R b 0 • Ket (0 : PrefixIndex n) from
      prefix_head_zero_slice n R b, prefix_run_smul, ih]
    have hR : R b 0 = (a : ℂ) := by
      unfold R
      rw [prefix_rotation_first]
      split_ifs <;> rfl
    rw [hR]
    change (a : ℂ) * prefixUniform n (2^n) x = prefixUniform (n+1) N (prefixAddress n (b,x))
    have hb : (prefixAddress n (b,x)).val < N := (prefixAddress n (b,x)).isLt
    simp only [prefixUniform, x.isLt, hb, ite_true]
    exact prefix_weight_mul_amplitude (q := N) (s := 2^n)
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- For every nonempty interval fitting the binary register, the
actual addressed circuit prepares the exact zero-frequency Fourier state. -/
theorem prefix_prepare_word_correct (n q : ℕ) (hq : 0 < q) (hcap : q ≤ 2^n) :
    prefixRun (prefixPrepareWord n q) (Ket (0 : PrefixIndex n)) = prefixUniform n q := by
  induction n generalizing q with
  | zero =>
    have hq1 : q = 1 := by omega
    subst q
    simpa [prefixPrepareWord, prefixFullWord] using prefix_full_word_correct 0
  | succ n ih =>
    let N := 2^n
    have hcap' : q ≤ N+N := by simpa only [pow_succ, mul_two] using hcap
    funext z
    obtain ⟨⟨b,x⟩,rfl⟩ := (prefixAddress n).surjective z
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    by_cases h : q ≤ 2^n
    · simp only [prefixPrepareWord, dite_eq_left h]
      have hs := congrFun (prefix_run_suffix none (prefixPrepareWord n q)
        (Ket (0 : PrefixIndex (n+1))) b) x
      simp only [true_or, ite_true] at hs
      rw [hs]
      have hz : (fun y => Ket (0 : PrefixIndex (n+1)) (prefixAddress n (b,y))) =
          if b=0 then Ket (0 : PrefixIndex n) else 0 := by
        funext y
        have he : prefixAddress n (b,y) = 0 ↔ b = 0 ∧ y = 0 := by
          rw [← prefix_address_zero n, (prefixAddress n).injective.eq_iff, Prod.mk.injEq]
        by_cases hzero : b = 0
        · subst b
          simp [Qatlib.Foundations.PureStateMath.Ket, he]
        · simp [Qatlib.Foundations.PureStateMath.Ket, he, hzero]
      rw [hz]
      rcases hb with rfl | rfl
      · change prefixRun (prefixPrepareWord n q) (Ket (0 : PrefixIndex n)) x = _
        rw [ih q hq h]
        simp [prefixUniform, prefix_zero_value]
      · change prefixRun (prefixPrepareWord n q) 0 x = _
        rw [prefix_run_zero]
        have hx : ¬(x.val+2^n < q) := by omega
        simp [prefixUniform, prefix_one_value, hx]
    · simp only [prefixPrepareWord, dite_eq_right h, prefixRun]
      rw [prefix_run_append]
      let r := q-N
      let a := prefixWeight q N
      let d := prefixWeight q r
      let R := prefixRotation a d
      let v := prefixHeadMatrix n R *ᵥ Ket (0 : PrefixIndex (n+1))
      have hsmall : N < q := Nat.lt_of_not_ge h
      have hr : 0 < r := by omega
      have hrle : r ≤ N := by omega
      change prefixRun ((prefixPrepareWord n r).map (PrefixGate.suffix (some 1)))
          (prefixRun ((prefixFullWord n).map (PrefixGate.suffix (some 0))) v)
          (prefixAddress n (b,x)) = _
      have ht := congrFun (prefix_run_suffix (some (1 : Fin 2)) (prefixPrepareWord n r)
        (prefixRun ((prefixFullWord n).map (PrefixGate.suffix (some 0))) v) b) x
      rw [ht, prefix_run_suffix]
      rw [show (fun y => v (prefixAddress n (b,y))) = R b 0 • Ket (0 : PrefixIndex n) from
        prefix_head_zero_slice n R b]
      rcases hb with rfl | rfl
      · change prefixRun (prefixFullWord n) (R 0 0 • Ket (0 : PrefixIndex n)) x = _
        rw [prefix_run_smul, prefix_full_word_correct, show R 0 0 = (a : ℂ) from rfl]
        have hx : x.val < q := x.isLt.trans (lt_of_not_ge h)
        simp only [Pi.smul_apply, smul_eq_mul, prefixUniform, x.isLt, ite_true]
        rw [prefix_zero_value, ite_eq_left hx]
        exact prefix_weight_mul_amplitude (s := N) hq (Nat.pow_pos (by decide))
      · change prefixRun (prefixPrepareWord n r) (R 1 0 • Ket (0 : PrefixIndex n)) x = _
        rw [prefix_run_smul, ih r hr hrle, show R 1 0 = (d : ℂ) from rfl]
        have he : x.val+2^n < q ↔ x.val < r := by unfold r N; omega
        simp only [Pi.smul_apply, smul_eq_mul, prefixUniform]
        rw [prefix_one_value]
        simp only [he]
        split_ifs
        · exact prefix_weight_mul_amplitude hq hr
        · simp

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
