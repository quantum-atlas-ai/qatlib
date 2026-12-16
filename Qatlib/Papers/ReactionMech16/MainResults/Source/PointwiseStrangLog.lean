/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ReactionMech16.MainResults.Source.Theorem1TrotterEnergyError
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.MatrixLog.BCHConvergence
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.MatrixLog.BCHHalfBudget

@[expose] public section

/-!
# Pointwise logarithm of a Strang step

Source: Reiher et al., arXiv:1605.03590v2, Appendix D, Theorem 1 and Lemmas
3–5. On a disk of absolute convergence, the actual symmetric product has a
Hermitian logarithmic generator at each nonzero real time. The constant and
quadratic logarithm coefficients vanish, and its linear coefficient is the
Hamiltonian. Comparing the convergent tail with a fixed control radius
gives a quadratic generator and smallest-eigenvalue error.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.ReactionMech16.MainResults.Source
open Qatlib.Papers.CommutLCHS26.MainResults
open BCHFormal BCHConvergence BCHHalfBudget SubdivisionPolynomial
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

namespace Qatlib.Papers.ReactionMech16.MainResults.Source

variable {I : Type} [Fintype I] [DecidableEq I] {M : ℕ}

/-- The ordered half-step generators of the paper's Strang product. -/
def strangSkewWord (Hs : Fin M → Matrix I I ℂ) : List (Matrix I I ℂ) :=
  recursiveSuzukiGenerators (List.ofFn fun j => (-Complex.I) • Hs j) 0

private theorem strang_word_mass_nonnegative (Hs : Fin M → Matrix I I ℂ) :
    0 ≤ suzukiMass (strangSkewWord Hs) :=
  List.sum_nonneg (fun x hx => by
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg A)

/-- A positive logarithm control radius for every finite list of Strang terms. -/
def strangLogRadius (Hs : Fin M → Matrix I I ℂ) : ℝ :=
  Real.log 2 / (2 * (1 + suzukiMass (strangSkewWord Hs)))

/-- The chosen radius satisfies the strict absolute-convergence bound. -/
theorem strang_log_radius_valid (Hs : Fin M → Matrix I I ℂ) :
    0 < strangLogRadius Hs ∧
      strangLogRadius Hs * suzukiMass (strangSkewWord Hs) < Real.log 2 := by
  have hm := strang_word_mass_nonnegative Hs
  have hd : 0 < 2 * (1 + suzukiMass (strangSkewWord Hs)) := by positivity
  have hr : 0 < strangLogRadius Hs := div_pos (Real.log_pos (by norm_num)) hd
  refine ⟨hr, ?_⟩
  calc
    _ < strangLogRadius Hs * (2 * (1 + suzukiMass (strangSkewWord Hs))) :=
      mul_lt_mul_of_pos_left (by linarith) hr
    _ = _ := div_mul_cancel₀ _ hd.ne'

/-- The formal logarithm of the same palindromic exponential word. -/
def strangLogSeries (Hs : Fin M → Matrix I I ℂ) : PowerSeries (Matrix I I ℂ) :=
  logSeries (wordSeries (strangSkewWord Hs))

/-- The local matrix logarithm given by the powers of U - 1. -/
def strangLocalLog (U : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑' r : ℕ, ((-1 : ℝ)^r / (r + 1)) • (U - 1)^(r+1)

/-- The time-dependent generator recovered from the Strang word's convergent logarithm. -/
def strangEffectiveHamiltonian (Hs : Fin M → Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (Complex.I / (t : ℂ)) • strangLocalLog (strangProduct Hs t)

private theorem reverse_ofFn {α : Type} (v : Fin M → α) :
    (List.ofFn v).reverse = List.ofFn (fun j => v j.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

private theorem complex_word_eq_strang (Hs : Fin M → Matrix I I ℂ) (t : ℝ) :
    complexWord (strangSkewWord Hs) (t : ℂ) = strangProduct Hs t := by
  simp only [complexWord, strangSkewWord, recursiveSuzukiGenerators, List.map_append,
    List.prod_append, List.map_ofFn, reverse_ofFn, Function.comp_def,
    strangProduct]
  have hstep (A : Matrix I I ℂ) :
      NormedSpace.exp ((t : ℂ) • ((1 / 2 : ℝ) • ((-Complex.I) • A))) =
        matrixExpEvo A (t / 2) := by
    rw [matrixExpEvo, ← Complex.coe_smul, smul_smul, smul_smul]
    push_cast
    congr 2
    ring
  simp only [hstep]

/-- The local logarithm of the actual Strang product equals the convergent word logarithm.
Absolute convergence justifies reordering the powers of the matrix difference U - 1. -/
theorem strang_evaluate_eq_product_log (Hs : Fin M → Matrix I I ℂ) (t : ℝ)
    (h : |t| * suzukiMass (strangSkewWord Hs) < Real.log 2) :
    evaluate (strangLogSeries Hs) (t : ℂ) = strangLocalLog (strangProduct Hs t) := by
  let ws := strangSkewWord Hs
  let f := wordSeries ws
  let z : ℂ := t
  let U := strangProduct Hs t
  have hmass := word_sub_one_bound ws z
  have hexp : Real.exp (‖z‖ * suzukiMass ws) < 2 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
    simpa only [z, ws, Complex.norm_real, Real.norm_eq_abs] using! h
  have hsmall : normMass (f - 1) z < 1 := hmass.2.trans_lt (by linarith)
  have hconst : f.constantCoeff = 1 := by simp [f, wordSeries]
  have hd : Summable (fun p : ℕ × ℕ =>
      ((-1 : ℝ)^p.1 / (p.1 + 1)) • scaled ((f - 1)^(p.1+1)) z p.2) :=
    (norm_summable_log_coefficients f z hmass.1 hsmall).of_norm
  have heval : evaluate (f - 1) z = U - 1 := by
    have hword := complexWord_hasSum ws z
    change HasSum (fun n => scaled f z n) _ at hword
    have hone := (norm_summable_one (I := I) z).of_norm
    calc
      _ = (∑' n : ℕ, (scaled f z n - scaled 1 z n)) := by
        simp only [evaluate, scaled, map_sub, smul_sub]
      _ = complexWord ws z - 1 := by
        rw [(hword.sub hone.hasSum).tsum_eq]
        change complexWord ws z - evaluate 1 z = _
        rw [evaluate_one]
      _ = _ := congrArg (fun A : Matrix I I ℂ => A - 1) (complex_word_eq_strang Hs t)
  have hrow (r : ℕ) : (∑' n : ℕ, ((-1 : ℝ)^r / (r + 1)) • scaled ((f - 1)^(r+1)) z n) =
      ((-1 : ℝ)^r / (r + 1)) • (U - 1)^(r+1) := by
    rw [tsum_const_smul'']
    change ((-1 : ℝ)^r / (r + 1)) • evaluate ((f - 1)^(r+1)) z = _
    rw [evaluate_pow _ _ hmass.1, heval]
  change evaluate (logSeries f) z = strangLocalLog U
  calc
    _ = ∑' n : ℕ, ∑' r : ℕ, ((-1 : ℝ)^r / (r + 1)) • scaled ((f - 1)^(r+1)) z n := by
      simp only [evaluate, scaled_log_coefficient f hconst]
    _ = ∑' r : ℕ, ∑' n : ℕ, ((-1 : ℝ)^r / (r + 1)) • scaled ((f - 1)^(r+1)) z n :=
      Summable.tsum_comm (f := fun r n : ℕ =>
        ((-1 : ℝ)^r / (r + 1)) • scaled ((f - 1)^(r+1)) z n) hd
    _ = _ := tsum_congr hrow

private theorem strang_log_scaled_coeffs (Hs : Fin M → Matrix I I ℂ) (z : ℂ) :
    scaled (strangLogSeries Hs) z 0 = 0 ∧
    scaled (strangLogSeries Hs) z 1 = (-(Complex.I * z)) • (∑ j, Hs j) ∧
    scaled (strangLogSeries Hs) z 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [strangLogSeries, scaled, logSeries, PowerSeries.coeff_mk,
      logCoefficient_zero, smul_zero]
  · simp only [strangLogSeries, scaled, logSeries, PowerSeries.coeff_mk, strangSkewWord,
      frozen_half_log_one, pow_one, List.sum_ofFn, ← Finset.smul_sum, smul_smul]
    rw [mul_neg, mul_comm z]
  · simp only [strangLogSeries, scaled, logSeries, PowerSeries.coeff_mk, strangSkewWord,
      frozen_half_log_even _ _ (show Even (2 : ℕ) by decide), smul_zero]

private theorem strang_log_tail_bound (Hs : Fin M → Matrix I I ℂ) (r t : ℝ)
    (ht : 0 < t) (htr : t ≤ r)
    (hR : r * suzukiMass (strangSkewWord Hs) < Real.log 2) :
    ‖evaluate (strangLogSeries Hs) (t : ℂ) - (-(Complex.I * (t : ℂ))) • (∑ j, Hs j)‖ ≤
      (t / r)^3 * normMass (strangLogSeries Hs) (r : ℂ) := by
  let f := strangLogSeries Hs
  have hr := ht.trans_le htr
  have hmass := strang_word_mass_nonnegative Hs
  have hs (s : ℝ) (hpos : 0 < s) (hle : s ≤ r) :
      Summable (fun j => ‖scaled f (s : ℂ) j‖) := by
    apply word_log_norm_summable
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_right hle hmass).trans_lt hR
  have htS := hs t ht htr
  have hrS := hs r hr le_rfl
  obtain ⟨h0, h1, h2⟩ := strang_log_scaled_coeffs Hs (t : ℂ)
  have htTail : evaluate f (t : ℂ) - (-(Complex.I * (t : ℂ))) • (∑ j, Hs j) =
      ∑' j : ℕ, scaled f (t : ℂ) (j + 3) := by
    have hsplit := htS.of_norm.sum_add_tsum_nat_add 3
    simp only [f, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, zero_add, add_zero]
      at hsplit
    exact sub_eq_iff_eq_add.mpr (hsplit.symm.trans (add_comm _ _))
  have hweights (j : ℕ) : ‖scaled f (t : ℂ) (j + 3)‖ ≤
      (t / r)^3 * ‖scaled f (r : ℂ) (j + 3)‖ := by
    have hp : t = (t / r) * r := (div_mul_cancel₀ t hr.ne').symm
    have hq : 0 ≤ t / r := div_nonneg ht.le hr.le
    have hq1 : t / r ≤ 1 := (div_le_one hr).mpr htr
    have hpow : (t / r)^(j+3) ≤ (t/r)^3 := by
      rw [pow_add, mul_comm]
      exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq1)
    calc
      _ = (t / r)^(j+3) * ‖scaled f (r : ℂ) (j + 3)‖ := by
        simp only [scaled, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht, abs_of_pos hr]
        conv_lhs => rw [hp, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  have hrt := (summable_nat_add_iff 3).2 hrS
  have htt := (summable_nat_add_iff 3).2 htS
  have hprefix : 0 ≤ ∑ j ∈ Finset.range 3, ‖scaled f (r : ℂ) j‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have htail : (∑' j : ℕ, ‖scaled f (r : ℂ) (j + 3)‖) ≤ normMass f (r : ℂ) := by
    rw [normMass, ← hrS.sum_add_tsum_nat_add 3]
    linarith
  rw [htTail]
  calc
    _ ≤ ∑' j : ℕ, ‖scaled f (t : ℂ) (j + 3)‖ := norm_tsum_le_tsum_norm htt
    _ ≤ (t / r)^3 * (∑' j : ℕ, ‖scaled f (r : ℂ) (j + 3)‖) := by
      rw [← tsum_mul_left]
      exact htt.tsum_le_tsum hweights (hrt.mul_left _)
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)

/-- At each positive time inside a control radius, the constructed Hermitian generator
exponentiates to the actual Strang product. The generator error is at most the radius
logarithm norm mass times t²/r³. Only the chosen product and time enter the generator. -/
theorem strang_effective_hamiltonian (Hs : Fin M → Matrix I I ℂ)
    (hHs : ∀ j, (Hs j).IsHermitian) (r t : ℝ) (ht : 0 < t) (htr : t ≤ r)
    (hR : r * suzukiMass (strangSkewWord Hs) < Real.log 2) :
    let K := strangEffectiveHamiltonian Hs t
    K.IsHermitian ∧ matrixExpEvo K t = strangProduct Hs t ∧
    ‖K - ∑ j, Hs j‖ ≤ normMass (strangLogSeries Hs) (r : ℂ) * t^2 / r^3 := by
  dsimp only
  let L := evaluate (strangLogSeries Hs) (t : ℂ)
  have hmass := strang_word_mass_nonnegative Hs
  have hsmall : t * suzukiMass (strangSkewWord Hs) < Real.log 2 :=
    (mul_le_mul_of_nonneg_right htr hmass).trans_lt hR
  have hKdef : strangEffectiveHamiltonian Hs t = (Complex.I / (t : ℂ)) • L := by
    rw [strangEffectiveHamiltonian, ← strang_evaluate_eq_product_log Hs t (by rwa [abs_of_pos ht])]
  have hskew : Lᴴ = -L := by
    have h (j : ℕ) : (scaled (strangLogSeries Hs) (t : ℂ) j)ᴴ =
        -scaled (strangLogSeries Hs) (t : ℂ) j := by
      have hc := unitary_half_log_skew (List.ofFn Hs) (by
        intro X hX
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hX
        exact (hHs a).eq) j
      simp only [List.map_ofFn, Function.comp_def] at hc
      simp only [scaled, strangLogSeries, logSeries, PowerSeries.coeff_mk,
        ← Complex.ofReal_pow, Complex.coe_smul, conjTranspose_smul, star_trivial,
        strangSkewWord, hc, smul_neg]
    simp only [L, evaluate, Matrix.conjTranspose_tsum, h, tsum_neg]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hleft : (-(Complex.I * (t : ℂ))) * (Complex.I / (t : ℂ)) = 1 := by
    calc
      _ = -(Complex.I ^ 2) * ((t : ℂ) / (t : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_sq, neg_neg, div_self htC, one_mul]
  have hright : (Complex.I / (t : ℂ)) * (-(Complex.I * (t : ℂ))) = 1 := by
    rwa [mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hKdef]
    change (((Complex.I / (t : ℂ)) • L)ᴴ) = (Complex.I / (t : ℂ)) • L
    rw [conjTranspose_smul, hskew]
    simp [Complex.conj_I, Complex.conj_ofReal, neg_div, neg_smul]
  · rw [matrixExpEvo, hKdef, smul_smul, hleft, one_smul]
    have h := exp_word_log (strangSkewWord Hs) (t : ℂ) (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using! hsmall)
    exact h.trans (complex_word_eq_strang Hs t)
  · have heq : strangEffectiveHamiltonian Hs t - ∑ j, Hs j =
        (Complex.I / (t : ℂ)) • (L - (-(Complex.I * (t : ℂ))) • (∑ j, Hs j)) := by
      rw [smul_sub, smul_smul, hright, one_smul, hKdef]
    rw [heq, norm_smul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ ≤ (1 / t) * ((t / r)^3 * normMass (strangLogSeries Hs) (r : ℂ)) :=
        mul_le_mul_of_nonneg_left (strang_log_tail_bound Hs r t ht htr hR) (by positivity)
      _ = _ := by
        have hr : r ≠ 0 := (ht.trans_le htr).ne'
        field_simp

/-- The smallest eigenvalue of the actual step's generator has the same error bound,
with the sum of the termwise coefficient errors added for a different target Hamiltonian. -/
theorem strang_effective_ground_energy [Nonempty I]
    (Hs Hts : Fin M → Matrix I I ℂ) (hHs : ∀ j, (Hs j).IsHermitian)
    (hHts : ∀ j, (Hts j).IsHermitian) (r t δ : ℝ) (ht : 0 < t) (htr : t ≤ r)
    (hR : r * suzukiMass (strangSkewWord Hts) < Real.log 2) (hδ : ∀ j, ‖Hs j - Hts j‖ ≤ δ) :
    let K := strangEffectiveHamiltonian Hts t
    ∃ hK : K.IsHermitian, matrixExpEvo K t = strangProduct Hts t ∧
      |smallestEigenvalue (∑ j, Hs j) (hermitian_sum Hs hHs) - smallestEigenvalue K hK| ≤
        normMass (strangLogSeries Hts) (r : ℂ) * t^2 / r^3 + (M : ℝ) * δ := by
  let K := strangEffectiveHamiltonian Hts t
  obtain ⟨hK, hevo, hgap⟩ := strang_effective_hamiltonian Hts hHts r t ht htr hR
  refine ⟨hK, hevo, lemma3_smallest_eigenvalue_gap_le _ _ (hermitian_sum Hs hHs) hK _ ?_⟩
  have hterm : ‖(∑ j, Hs j) - ∑ j, Hts j‖ ≤ (M : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun j _ => hδ j)
    exact (norm_sum_le _ _).trans (by simpa using hsum)
  calc
    ‖(∑ j, Hs j) - K‖ = ‖((∑ j, Hs j) - ∑ j, Hts j) + ((∑ j, Hts j) - K)‖ := by
      congr 1
      abel
    _ ≤ ‖(∑ j, Hs j) - ∑ j, Hts j‖ + ‖(∑ j, Hts j) - K‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_sub_rev (∑ j, Hts j)]
      exact (add_le_add hterm hgap).trans_eq (add_comm _ _)

end Qatlib.Papers.ReactionMech16.MainResults.Source
