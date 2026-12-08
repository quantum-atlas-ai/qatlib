/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QHamDescent23.MainResults.HammingEncoding.HammingStates
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Homogeneous XXZ exchange in the physical Dicke basis

The bath kets are amplitudes on actual bit strings. True bits label spin up,
so their collective spin-z is minus half the public Pauli-z convention.
Separating the weight-raising and weight-lowering flips gives the paired
sector in the source Hamiltonian and its exact recurrence.

## References

* [He et al. (2019)][HeChesiLinGuan2019XXZ], arXiv:1810.03012v4, Eq. (2) and
  Supplement Eqs. (S2), (S5)–(S7), (S12).
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix
open Matrix
open Qatlib.Papers.QHamDescent23.MainResults
open Qatlib.Papers.QHamDescent23.MainResults.HammingEncoding

namespace Qatlib.Papers.XXZExact18.MainResults

noncomputable section

/-- Restrict a bath ket to its Dicke weight layer. -/
def weightLayer {N : ℕ} (n : ℕ) (ψ : Ket (BitString N)) : Ket (BitString N) :=
  fun b => if weight b = n then ψ b else 0

/-- Collective raising: keep precisely those single-bit transitions that increase weight. -/
def bathRaise {N : ℕ} (ψ : Ket (BitString N)) : Ket (BitString N) :=
  fun b => if weight b = 0 then 0 else sxApply (weightLayer (weight b - 1) ψ) b

/-- Collective lowering: keep precisely those single-bit transitions that decrease weight. -/
def bathLower {N : ℕ} (ψ : Ket (BitString N)) : Ket (BitString N) :=
  fun b => sxApply (weightLayer (weight b + 1) ψ) b

/-- The ladder coefficient connecting adjacent normalized Dicke weights. -/
def ladder (N n : ℕ) : ℝ :=
  Real.sqrt ((n + 1 : ℝ) * ((N : ℝ) - n))

/-- Projection of a normalized Dicke state onto a single weight layer. -/
private theorem weightLayer_hamming (N n k : ℕ) :
    weightLayer n (hammingState N k) = if n = k then hammingState N k else 0 := by
  funext b
  by_cases h : n = k
  · subst n
    by_cases hb : weight b = k <;> simp [weightLayer, hammingState, hb]
  · by_cases hb : weight b = n <;> simp [weightLayer, hammingState, hb, h]

/-- Convert the public binomial normalization of the raising term to the XXZ coefficient. -/
private theorem sxCoeffUp_eq_ladder (N n : ℕ) (hn : n < N) :
    sxCoeffUp N n = (ladder N n : ℂ) := by
  have h0 : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos (by omega : n ≤ N)
  have h1 : 0 ≤ (N.choose (n + 1) : ℝ) := by positivity
  have hcast : (N.choose (n + 1) : ℝ) * (n + 1 : ℝ) =
      (N.choose n : ℝ) * ((N : ℝ) - n) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq N n)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn.le] using h
  have hright : (0 : ℝ) ≤ (N : ℝ) - n := by exact sub_nonneg.mpr (by exact_mod_cast hn.le)
  have heq : (n + 1 : ℝ) * Real.sqrt ((N.choose (n + 1) : ℝ) / N.choose n) =
      ladder N n := by
    symm
    rw [ladder, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (div_nonneg h1 h0.le)]
    have hd : (N.choose (n + 1) : ℝ) / N.choose n * (n + 1 : ℝ) =
        (N : ℝ) - n := by
      rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt h0)]
      exact hcast.trans (mul_comm _ _)
    calc
      (n + 1 : ℝ) * ((N : ℝ) - n) =
          (n + 1 : ℝ) * ((N.choose (n + 1) : ℝ) / N.choose n * (n + 1 : ℝ)) := by rw [hd]
      _ = _ := by ring
  simpa [sxCoeffUp, Nat.cast_add, Nat.cast_one] using congrArg Complex.ofReal heq

/-- The lowering term has the same coefficient as the reverse raising term. -/
private theorem sxCoeffDown_eq_ladder (N n : ℕ) (hn : n < N) :
    sxCoeffDown N (n + 1) = (ladder N n : ℂ) := by
  have h0 : (0 : ℝ) < N.choose (n + 1) := by
    exact_mod_cast Nat.choose_pos (by omega : n + 1 ≤ N)
  have h1 : 0 ≤ (N.choose n : ℝ) := by positivity
  have hright : (0 : ℝ) ≤ (N : ℝ) - n := by exact sub_nonneg.mpr (by exact_mod_cast hn.le)
  have hcast : (N.choose (n + 1) : ℝ) * (n + 1 : ℝ) =
      (N.choose n : ℝ) * ((N : ℝ) - n) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq N n)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn.le] using h
  have hshift : N - (n + 1) + 1 = N - n := by omega
  have heq : ((N : ℝ) - n) * Real.sqrt ((N.choose n : ℝ) / N.choose (n + 1)) =
      ladder N n := by
    symm
    rw [ladder, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (div_nonneg h1 h0.le)]
    field_simp
    linear_combination ((N : ℝ) - n) * hcast
  simpa [sxCoeffDown, hshift, Nat.cast_sub hn.le] using congrArg Complex.ofReal heq

/-- The physical raising operator takes the lower Dicke layer into its successor. -/
theorem bath_raise_dicke (N n : ℕ) (hn : n < N) :
    bathRaise (hammingState N n) = (ladder N n : ℂ) • hammingState N (n + 1) := by
  funext b
  by_cases hb : weight b = n + 1
  · have hpos : weight b ≠ 0 := by omega
    have hp : weight b - 1 = n := by omega
    simp only [bathRaise, hpos, ite_false, weightLayer_hamming, hp, ite_true]
    rw [source_lemma7_sx_action N n hn.le]
    have hne : n + 1 ≠ n - 1 := by omega
    simp [sxImage, sxCoeffUp_eq_ladder N n hn, hammingState, hb, hne]
  · have hp : weight b - 1 ≠ n ∨ weight b = 0 := by omega
    rcases hp with hp | hz
    · simp [bathRaise, weightLayer_hamming, hp, sxApply, hammingState, hb]
    · simp [bathRaise, hz, hammingState]

/-- The physical lowering operator takes a successor Dicke layer into its predecessor. -/
theorem bath_lower_dicke (N n : ℕ) (hn : n < N) :
    bathLower (hammingState N (n + 1)) = (ladder N n : ℂ) • hammingState N n := by
  funext b
  by_cases hb : weight b = n
  · simp only [bathLower, weightLayer_hamming, hb, ite_true]
    rw [source_lemma7_sx_action N (n + 1) (by omega)]
    have hne : n ≠ n + 1 + 1 := by omega
    simp [sxImage, sxCoeffDown_eq_ladder N n hn, hammingState, hb, hne]
  · simp [bathLower, weightLayer_hamming, sxApply, hammingState, hb]

/-- The top Dicke weight has no raising transition, including the empty bath. -/
theorem bath_raise_top (N : ℕ) : bathRaise (hammingState N N) = 0 := by
  funext b
  by_cases h : weight b = 0
  · simp [bathRaise, h]
  · have hh := weight_le b
    have hp : weight b - 1 ≠ N := by omega
    simp [bathRaise, h, weightLayer_hamming, hp, sxApply]

/-- The bottom Dicke weight has no lowering transition. -/
theorem bath_lower_bottom (N : ℕ) : bathLower (hammingState N 0) = 0 := by
  funext b
  simp [bathLower, weightLayer_hamming, sxApply]

/-- The longitudinal energy of the central-up basis vector at bath weight `n`. -/
def spinEnergy (N n : ℕ) (B Δ : ℝ) : ℝ :=
  B / 2 + ((n : ℝ) - (N : ℝ) / 2) * Δ

/-- Action of the homogeneous source Hamiltonian on physical central-up and central-down kets. -/
def homogeneousAction {N : ℕ} (A B Δ : ℝ)
    (ψ : Ket (BitString N) × Ket (BitString N)) :
    Ket (BitString N) × Ket (BitString N) :=
  ((B / 2 : ℂ) • ψ.1 - (Δ / 2 : ℂ) • szApply ψ.1 + (A : ℂ) • bathLower ψ.2,
    -(B / 2 : ℂ) • ψ.2 + (Δ / 2 : ℂ) • szApply ψ.2 + (A : ℂ) • bathRaise ψ.1)

/-- Embed the ordered pair `(|up,n⟩, |down,n+1⟩)` in the actual spin register. -/
def pairKet (N n : ℕ) (v : Fin 2 → ℂ) :
    Ket (BitString N) × Ket (BitString N) :=
  (v 0 • hammingState N n, v 1 • hammingState N (n + 1))

/-- Source Hamiltonian restricted to one adjacent Dicke pair. -/
def pairHamiltonian (N n : ℕ) (A B Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(spinEnergy N n B Δ : ℂ), (A * ladder N n : ℂ);
     (A * ladder N n : ℂ), -(spinEnergy N (n + 1) B Δ : ℂ)]

/-- The collective raising operator commutes with scalar multiplication. -/
private theorem bathRaise_smul {N : ℕ} (c : ℂ) (ψ : Ket (BitString N)) :
    bathRaise (c • ψ) = c • bathRaise ψ := by
  funext b
  by_cases hb : weight b = 0
  · simp [bathRaise, hb]
  · simp only [bathRaise, hb, ite_false, sxApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : weight (flipBit i b) = weight b - 1 <;> simp [weightLayer, h]

/-- The collective lowering operator commutes with scalar multiplication. -/
private theorem bathLower_smul {N : ℕ} (c : ℂ) (ψ : Ket (BitString N)) :
    bathLower (c • ψ) = c • bathLower ψ := by
  funext b
  simp only [bathLower, sxApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : weight (flipBit i b) = weight b + 1 <;> simp [weightLayer, h]

/-- The collective diagonal Pauli action commutes with scalar multiplication. -/
private theorem szApply_smul {N : ℕ} (c : ℂ) (ψ : Ket (BitString N)) :
    szApply (c • ψ) = c • szApply ψ := by
  funext b
  simp only [szApply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact physical intertwining for both initial spin directions and all in-range pairs. -/
theorem homogeneous_pair_action (N n : ℕ) (hn : n < N) (A B Δ : ℝ) (v : Fin 2 → ℂ) :
    homogeneousAction A B Δ (pairKet N n v) =
      pairKet N n (pairHamiltonian N n A B Δ *ᵥ v) := by
  simp only [pairKet, homogeneousAction, bathLower_smul, bathRaise_smul, szApply_smul,
    bath_lower_dicke N n hn, bath_raise_dicke N n hn, source_lemma7_sz_action N n hn.le,
    source_lemma7_sz_action N (n + 1) (by omega)]
  congr 1 <;> funext b <;>
    simp [pairHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, spinEnergy] <;> ring

/-- At maximal bath weight the isolated central-up ket has only its longitudinal energy. -/
theorem homogeneous_up_top (N : ℕ) (A B Δ : ℝ) :
    homogeneousAction A B Δ (hammingState N N, 0) =
      ((spinEnergy N N B Δ : ℂ) • hammingState N N, 0) := by
  have hzero : bathLower (0 : Ket (BitString N)) = 0 := by
    funext b
    simp [bathLower, sxApply, weightLayer]
  apply Prod.ext
  · funext b
    simp [homogeneousAction, hzero, source_lemma7_sz_action N N le_rfl, spinEnergy]
    ring
  · funext b
    simp [homogeneousAction, bath_raise_top, szApply]

/-- At minimal bath weight the isolated central-down ket has only its longitudinal energy. -/
theorem homogeneous_down_bottom (N : ℕ) (A B Δ : ℝ) :
    homogeneousAction A B Δ (0, hammingState N 0) =
      (0, -(spinEnergy N 0 B Δ : ℂ) • hammingState N 0) := by
  have hzero : bathRaise (0 : Ket (BitString N)) = 0 := by
    funext b
    simp [bathRaise, sxApply, weightLayer]
  apply Prod.ext
  · funext b
    simp [homogeneousAction, bath_lower_bottom, szApply]
  · funext b
    simp [homogeneousAction, hzero, source_lemma7_sz_action N 0 (Nat.zero_le N), spinEnergy]
    ring

/-- The square of the centered two-sector matrix is the source squared frequency over four. -/
theorem centered_pair_square (N n : ℕ) (hn : n < N) (A B Δ : ℝ) :
    (pairHamiltonian N n A B Δ + ((Δ / 2 : ℝ) : ℂ) • 1) ^ 2 =
      ((((B + (2 * (n : ℝ) + 1 - N) * Δ)^2 +
        4 * ((n + 1 : ℝ) * ((N : ℝ) - n)) * A^2) / 4 : ℝ) : ℂ) • 1 := by
  have hs : ladder N n ^ 2 = (n + 1 : ℝ) * ((N : ℝ) - n) := by
    have hh : (0 : ℝ) ≤ (N : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hn.le)
    exact Real.sq_sqrt (by positivity)
  have hsc : (ladder N n : ℂ)^2 = (n + 1 : ℂ) * ((N : ℂ) - n) := by
    exact_mod_cast hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, pairHamiltonian, spinEnergy] <;>
    ring_nf
  all_goals
    rw [hsc]
    ring

/-- The physical power series stays in the same adjacent pair, at every polynomial order. -/
theorem homogeneous_pair_iterate (N n : ℕ) (hn : n < N) (A B Δ : ℝ)
    (m : ℕ) (v : Fin 2 → ℂ) :
    (homogeneousAction (N := N) A B Δ)^[m] (pairKet N n v) =
      pairKet N n (pairHamiltonian N n A B Δ ^ m *ᵥ v) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, homogeneous_pair_action N n hn, pow_succ',
        Matrix.mulVec_mulVec]

/-- Exactly the finite Holstein–Primakoff creation coefficient on the physical sectors
of Eq. (8), including the truncated top transition. -/
theorem finite_hp_coefficient (N n : ℕ) (hN : 0 < N) (_hn : n ≤ N) :
    ladder N n =
      Real.sqrt N * Real.sqrt (n + 1 : ℝ) * Real.sqrt (1 - (n : ℝ) / N) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [ladder, ← Real.sqrt_mul hp.le, ← Real.sqrt_mul (mul_nonneg hp.le (by positivity))]
  congr 1
  field_simp [ne_of_gt hp]

/-- With (A=0), the actual physical action has no spin flip even on the first nontrivial pair.
This rules out the coefficient-one transverse term printed before (S5). -/
theorem missing_exchange_counterexample :
    (pairHamiltonian 1 0 0 0 0) 1 0 = 0 ∧
      (ladder 1 0 : ℂ) = 1 := by
  norm_num [pairHamiltonian, ladder]

/-- The spin-down column has its flip in the spin-up component. At nonzero exchange the
same-spin ket printed for that component of the initial condition cannot be correct. -/
theorem wrong_spin_counterexample :
    (pairHamiltonian 1 0 1 0 0 *ᵥ ![0, 1]) 0 = (1 : ℂ) ∧
      (pairHamiltonian 1 0 1 0 0 *ᵥ ![0, 1]) 1 = (0 : ℂ) := by
  norm_num [pairHamiltonian, ladder, spinEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At power zero, the two distinct initial spin vectors in a common physical pair
disprove the unnumbered equality of the full vectors following (S9). -/
theorem distinct_initial_vectors :
    (homogeneousAction (N := 1) 1 0 0)^[0] (pairKet 1 0 ![0, 1]) ≠
      (homogeneousAction (N := 1) 1 0 0)^[0] (pairKet 1 0 ![1, 0]) := by
  intro h
  have hket : hammingState 1 0 = 0 := by
    simpa [pairKet] using (congrArg Prod.fst h).symm
  have hnorm := source_lemma5_hamming_orthonormal 1 0 0 (by omega) (by omega)
  simp [hket, bracket] at hnorm

end

end Qatlib.Papers.XXZExact18.MainResults
