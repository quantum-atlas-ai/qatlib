/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.Lemma8Bound
public import Qatlib.Papers.HamLCUSim12.TaylorBounds.Lemma9Remainder.Lemma9
public import Qatlib.Papers.HamLCUSim12.Multiproduct.SharpStirlingFold

/-!
# From exponential-word Taylor defects to the LCU operator error

[ChildsWiebe2012], Lemmas 8–9, use a finite-order polynomial identity and
a norm bound on the remaining terms. We instantiate the remainder with
actual ordered words of Hamiltonian exponentials and with the target
exponential. A generator budget and an explicit small-time condition
give the node-wise norm premise of Lemma 8 in the Euclidean operator
norm. The low-order Taylor defect identities remain algebraic inputs,
which can be supplied for a particular choice of product words.

See [the preprint](https://arxiv.org/abs/1202.5822).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.TaylorBounds

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.HamLCUSim12.TaylorBounds
open Qatlib.Papers.HamLCUSim12.TaylorBounds.Lemma9Remainder
open Qatlib.Papers.HamLCUSim12.FullSimulation.Lemma8Bound
open Qatlib.Papers.HamLCUSim12.Multiproduct
open scoped BigOperators Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A uniform word generator bound gives the operator Taylor remainder
at nonnegative time with the exact factorial denominator. -/
theorem ordered_word_remainder_of_generator_bound {M n : ℕ}
    (a : Fin M → ℝ) (H : Fin M → Matrix I I ℂ) {t G : ℝ}
    (ht : 0 ≤ t) (hG : ∑ j, |a j| * ‖H j‖ ≤ G) :
    ‖expProductMul (fun j => HamiltonianEvolution (H j) (a j * t)) -
      expProductTaylor (expProductGenerator a H) t n‖ ≤
      (G * t) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (G * t) := by
  let x := ∑ j, |a j| * ‖H j‖ * |t|
  have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ => by positivity
  have he : x ≤ G * t := by
    dsimp [x]
    rw [abs_of_nonneg ht, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hG ht
  have hbound := lemma9_taylor_remainder M a H t n
  refine hbound.trans ?_
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx he _) (by positivity)
  · exact Real.exp_le_exp.mpr he
  · exact (Real.exp_pos _).le
  · exact div_nonneg (pow_nonneg (hx.trans he) _) (by positivity)

/-- The same operator remainder can be bounded using the sharp leading
Stirling factor. This keeps the square-root denominator explicit. -/
theorem ordered_word_remainder_stirling {M n : ℕ}
    (a : Fin M → ℝ) (H : Fin M → Matrix I I ℂ) {t G : ℝ}
    (ht : 0 ≤ t) (hG : ∑ j, |a j| * ‖H j‖ ≤ G) :
    ‖expProductMul (fun j => HamiltonianEvolution (H j) (a j * t)) -
      expProductTaylor (expProductGenerator a H) t n‖ ≤
      ((G * t * Real.exp 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) /
        Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ))) * Real.exp (G * t) := by
  have hG0 : 0 ≤ G := (Finset.sum_nonneg fun _ _ => by positivity).trans hG
  exact (ordered_word_remainder_of_generator_bound (n := n) a H ht hG).trans
    (mul_le_mul_of_nonneg_right
      (pow_div_factorial_le_stirling (Nat.succ_pos n) (mul_nonneg hG0 ht)) (Real.exp_pos _).le)

/-- The target operator is the one-factor exponential word. -/
private theorem one_factor_evolution (U : Matrix I I ℂ) (t : ℝ) :
    expProductMul (fun _ : Fin 1 => HamiltonianEvolution U (1 * t)) =
      HamiltonianEvolution U t := by
  simp [expProductMul, List.ofFn_succ]

/-- For real exponential words, the exact Taylor defect identity and
the generator budget imply the node-wise operator-norm bound required
by the multiproduct theorem. Applying the coefficient moments then
gives the printed LCU approximation bound. -/
theorem actual_word_multiproduct_operator_bound (k : ℕ) (hk : 1 ≤ k)
    (m h t : ℝ) (hm : 0 ≤ m) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (count : Fin (k + 1) → ℕ)
    (a : (q : Fin (k + 1)) → Fin (count q) → ℝ)
    (H : (q : Fin (k + 1)) → Fin (count q) → Matrix I I ℂ)
    (U : Matrix I I ℂ) (D : ℕ → Matrix I I ℂ)
    (C nodes : Fin (k + 1) → ℝ)
    (hC : ∀ q, |C q| ≤ 2) (hmass : ∑ q, C q = 1)
    (hmom : ∀ l : ℕ, l < k → (∑ q, C q / nodes q ^ (2 * k + 2 * l)) = 0)
    (hbudget : ∀ q, ∑ j, |a q j| * ‖H q j‖ ≤ (4 / 3) * m * ((5 : ℝ) / 3) ^ (k - 1) * h)
    (hU : ‖U‖ ≤ (4 / 3) * m * ((5 : ℝ) / 3) ^ (k - 1) * h)
    (hsmall : ((4 / 3) * m * ((5 : ℝ) / 3) ^ (k - 1) * h) * t ≤ Real.log (61 / 60))
    (hTaylor : ∀ q,
      expProductTaylor (expProductGenerator (a q) (H q)) t (4 * k) -
          expProductTaylor (expProductGenerator (fun _ : Fin 1 => 1) (fun _ => U)) t (4 * k) =
        ∑ l : Fin k, (t ^ (2 * k + 1 + 2 * (l : ℕ)) /
          nodes q ^ (2 * k + 2 * (l : ℕ))) • D (l : ℕ)) :
    ‖(∑ q, C q • expProductMul (fun j => HamiltonianEvolution (H q j) (a q j * t))) -
      HamiltonianEvolution U t‖ ≤ (2 * m * ((5 : ℝ) / 3) ^ (k - 1) * h * t) ^ (4 * k + 1) := by
  let G := (4 / 3) * m * ((5 : ℝ) / 3) ^ (k - 1) * h
  let p := 4 * k + 1
  let R := (G * t) ^ p / (p.factorial : ℝ) * Real.exp (G * t)
  let P := expProductTaylor (expProductGenerator (fun _ : Fin 1 => 1) (fun _ => U)) t (4 * k)
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hUbudget : ∑ j : Fin 1, |(1 : ℝ)| * ‖U‖ ≤ G := by simpa using hU
  have hUrem : ‖HamiltonianEvolution U t - P‖ ≤ R := by
    simpa only [one_factor_evolution, P, R, p] using
      ordered_word_remainder_of_generator_bound (n := 4 * k)
        (fun _ : Fin 1 => 1) (fun _ => U) ht hUbudget
  have hexp : Real.exp (G * t) ≤ 61 / 60 :=
    (Real.exp_le_exp.mpr hsmall).trans_eq (Real.exp_log (by norm_num))
  have hfac : (2 : ℝ) ≤ (p.factorial : ℝ) := by
    have hnat : 2 ≤ p.factorial :=
      (show 2 ≤ (2 : ℕ).factorial by decide).trans (Nat.factorial_le (by dsimp [p]; omega))
    exact_mod_cast hnat
  have hnorm : R + R ≤ (61 / 60) * G ^ p * t ^ p := by
    have hrat : 2 / (p.factorial : ℝ) ≤ 1 := by
      exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hfac)
    have hb : 0 ≤ (G * t) ^ p * (2 / (p.factorial : ℝ)) := by positivity
    calc
      _ = ((G * t) ^ p * (2 / (p.factorial : ℝ))) * Real.exp (G * t) := by dsimp [R]; ring
      _ ≤ ((G * t) ^ p * (2 / (p.factorial : ℝ))) * (61 / 60) :=
        mul_le_mul_of_nonneg_left hexp hb
      _ ≤ ((G * t) ^ p * 1) * (61 / 60) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (by norm_num)
      _ = _ := by rw [mul_pow]; ring
  apply lemma8_multiproduct_bound k hk m h t hm hh ht C nodes hmass hmom
    (HamiltonianEvolution U)
    (fun q s => expProductMul (fun j => HamiltonianEvolution (H q j) (a q j * s))) D hC
  intro q
  let W := expProductMul (fun j => HamiltonianEvolution (H q j) (a q j * t))
  let Pq := expProductTaylor (expProductGenerator (a q) (H q)) t (4 * k)
  have hWrem : ‖W - Pq‖ ≤ R :=
    ordered_word_remainder_of_generator_bound (n := 4 * k) (a q) (H q) ht (hbudget q)
  calc
    _ = ‖(W - Pq) - (HamiltonianEvolution U t - P)‖ := by
      rw [← hTaylor q]
      congr 1
      dsimp [W, Pq, P]
      abel
    _ ≤ ‖W - Pq‖ + ‖HamiltonianEvolution U t - P‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add hWrem hUrem
    _ ≤ _ := hnorm

end Qatlib.Papers.HamLCUSim12.TaylorBounds
