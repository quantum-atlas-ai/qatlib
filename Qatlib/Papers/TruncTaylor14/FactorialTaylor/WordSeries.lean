/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.ScaleEightCoherentAmplification
public import Qatlib.Papers.TruncTaylor14.FactorialTaylor.Equation19Tail.SourceEquation19
public import Qatlib.Papers.TruncTaylor14.FactorialTaylor.LogLogCutoff.SourceEquation18

@[expose] public section

/-!
# Taylor words and the final segment of a Hamiltonian simulation

Equations (17)–(21) of [BerryEtAl2015Taylor] use all finite words in a unitary
decomposition of the Hamiltonian. Products follow the printed order of the letters.
The sum is absolutely convergent, so its value is independent of how the words are
enumerated. For a finite cutoff, `taylorWordCoefficient` puts the power of `-i`
in the coefficient. The corresponding unpadded coefficient mass is `taylorS0`.

The one-qubit correction uses that mass, including on the short final segment.
Its compression can be compared directly with the evaluated, padded Taylor program.
No equality of the two workspaces or of their gate costs is required.

## Main statements

* `source_equation17` sums the weights and the matrix series over all lengths and words.
* `finite_prefix` identifies the truncation with the polynomial used by the Taylor program.
* `compensated_encoding` adds a single Boolean register to the unpadded encoding.
* `segment_normalization` counts the full segments and the possible short last segment,
  and bounds the normalization defect at the factorial cutoff.
* `segment_cutoff_rate` relates this same cutoff to the continuous ratio `T / ε`.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], arXiv:1412.4687v1, p. 3.
-/

open Matrix
open scoped Classical Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution Ket TensorGate tensorGate_unitary)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_unitary_le_one)
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.TruncTaylor14.FactorialTaylor.Equation19Tail

namespace Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries

variable {J I : Type}

/-- The scalar weight of a length-`k` word for a segment of duration `τ`. -/
noncomputable def wordWeight (h : J → ℝ) (τ : ℝ) (w : Σ k : ℕ, Fin k → J) : ℝ :=
  τ ^ w.1 / w.1.factorial * ∏ i, h (w.2 i)

variable [Fintype I] [DecidableEq I]

/-- The ordered product of the letters, including the phase `(-i)^k`. -/
noncomputable def wordOperator (U : J → Matrix I I ℂ) (w : Σ k : ℕ, Fin k → J) :
    Matrix I I ℂ :=
  (-Complex.I) ^ w.1 • (List.ofFn fun i => U (w.2 i)).prod

private theorem letters_unitary (U : J → Matrix I I ℂ) (hU : ∀ j, U j ∈ unitaryGroup I ℂ)
    {k : ℕ} (w : Fin k → J) :
    (List.ofFn fun i => U (w i)).prod ∈ unitaryGroup I ℂ := by
  apply Submonoid.list_prod_mem
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact hU (w i)

private theorem operator_unitary (U : J → Matrix I I ℂ) (hU : ∀ j, U j ∈ unitaryGroup I ℂ)
    (w : Σ k : ℕ, Fin k → J) : wordOperator U w ∈ unitaryGroup I ℂ := by
  have hi : -Complex.I ∈ unitary ℂ := by constructor <;> simp
  exact Unitary.smul_mem_of_mem ((unitary ℂ).pow_mem hi w.1) (letters_unitary U hU w.2)

variable [Fintype J]

private theorem level_mass (h : J → ℝ) (τ : ℝ) (k : ℕ) :
    ∑ w : Fin k → J, wordWeight h τ ⟨k, w⟩ = (τ * ∑ j, h j) ^ k / k.factorial := by
  simp only [wordWeight, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun _ : Fin k => h), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow]
  ring

-- Prepending a letter multiplies on the left. Only scalar weights commute.
private theorem weighted_products (h : J → ℝ) (U : J → Matrix I I ℂ) (k : ℕ) :
    (∑ w : Fin k → J, (∏ i, (h (w i) : ℂ)) • (List.ofFn fun i => U (w i)).prod) =
      (∑ j, (h j : ℂ) • U j) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => J)).sum_comp,
      Fintype.sum_prod_type, pow_succ', ← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      Fin.cons_zero, Fin.cons_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (h j : ℂ)]

private theorem level_matrix (h : J → ℝ) (U : J → Matrix I I ℂ) (τ : ℝ) (k : ℕ) :
    (∑ w : Fin k → J, (wordWeight h τ ⟨k, w⟩ : ℂ) • wordOperator U ⟨k, w⟩) =
      (k.factorial : ℂ)⁻¹ • (((-Complex.I * (τ : ℂ)) • (∑ j, (h j : ℂ) • U j)) ^ k) := by
  rw [_root_.smul_pow, ← weighted_products, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [wordWeight, wordOperator, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_prod, smul_smul, mul_pow]
  congr 1
  ring

/-- In Eq. (17) of [BerryEtAl2015Taylor], the entire family of finite words has
weight `exp (τ ∑ h)`. Its matrix series converges absolutely to the exponential
of the weighted sum. Zero weights and zero duration are allowed. The unitary
letters need not commute. -/
theorem source_equation17 (h : J → ℝ) (U : J → Matrix I I ℂ) (τ : ℝ)
    (hh : ∀ j, 0 ≤ h j) (hU : ∀ j, U j ∈ unitaryGroup I ℂ) (hτ : 0 ≤ τ) :
    let H := ∑ j, (h j : ℂ) • U j
    let term := fun w => (wordWeight h τ w : ℂ) • wordOperator U w
    (∀ w, 0 ≤ wordWeight h τ w ∧ wordOperator U w ∈ unitaryGroup I ℂ) ∧
    HasSum (wordWeight h τ) (Real.exp (τ * ∑ j, h j)) ∧
    Summable (fun w => ‖term w‖) ∧ HasSum term (HamiltonianEvolution H τ) := by
  intro H term
  have nonneg (w : Σ k : ℕ, Fin k → J) : 0 ≤ wordWeight h τ w :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hh _)
  have mass : HasSum (wordWeight h τ) (Real.exp (τ * ∑ j, h j)) := by
    rw [Real.exp_eq_exp_ℝ]
    have levels := NormedSpace.expSeries_div_hasSum_exp (τ * ∑ j, h j)
    refine levels.sigma_of_hasSum (fun k => ?_) ?_
    · rw [← level_mass]
      exact hasSum_fintype _
    · refine (summable_sigma_of_nonneg nonneg).mpr ⟨fun k => (hasSum_fintype _).summable, ?_⟩
      simpa only [tsum_fintype, level_mass] using levels.summable
  have summable : Summable term := by
    apply mass.summable.of_norm_bounded
    intro w
    unfold term
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (nonneg w)]
    exact mul_le_of_le_one_right (nonneg w) (l2_norm_unitary_le_one (operator_unitary U hU w))
  refine ⟨fun w => ⟨nonneg w, operator_unitary U hU w⟩, mass, summable.norm, ?_⟩
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((-Complex.I * (τ : ℂ)) • H)).sigma_of_hasSum (fun k => ?_) summable
  unfold H
  rw [← level_matrix]
  exact hasSum_fintype _

private theorem coefficient_mass (h : J → ℝ) (τ : ℝ) (K : ℕ) :
    coefficientMass (taylorWordCoefficient h τ (K := K)) = taylorS0 h τ K := by
  rw [coefficientMass, Fintype.sum_sigma, taylorS0, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [abs_taylorWordCoefficient, ← Finset.mul_sum, taylor_sum_prod_abs, mul_pow]
  ring

/-- The finite index in Eq. (20) selects exactly the prefix through degree `K`.
Moving the phase from the ordered product into `taylorWordCoefficient` preserves
each matrix term. The coefficient mass is `taylorS0` and the sum is the evaluated
Taylor polynomial. This identity also holds for signed coefficients and times. -/
theorem finite_prefix (h : J → ℝ) (U : J → Matrix I I ℂ) (τ : ℝ) (K : ℕ) :
    let c := taylorWordCoefficient h τ (K := K)
    let A := fun w : Σ k : Fin (K + 1), Fin k.val → J => (List.ofFn fun i => U (w.2 i)).prod
    let index := fun w : Σ k : Fin (K + 1), Fin k.val → J =>
      (⟨w.1.val, w.2⟩ : Σ k : ℕ, Fin k → J)
    (∀ w, ‖c w‖ = |wordWeight h τ (index w)| ∧
      c w • A w = (wordWeight h τ (index w) : ℂ) • wordOperator U (index w)) ∧
    coefficientMass c = taylorS0 h τ K ∧
    (∑ w, c w • A w) = Polynomial.aeval (∑ j, (h j : ℂ) • U j)
      (exponentialTaylorPolynomial τ (K + 1)) := by
  intro c A index
  have same (w) : c w • A w = (wordWeight h τ (index w) : ℂ) • wordOperator U (index w) := by
    simp only [c, A, index, taylorWordCoefficient, wordWeight, wordOperator, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_prod,
      smul_smul, mul_pow]
    congr 1
    ring
  refine ⟨fun w => ⟨?_, same w⟩, coefficient_mass h τ K, ?_⟩
  · simp [c, abs_taylorWordCoefficient, index, wordWeight, abs_mul, abs_div, abs_pow, Finset.abs_prod]
  · rw [Fintype.sum_sigma, aeval_exponentialTaylorPolynomial, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    exact (Finset.sum_congr rfl fun w _ => same ⟨k, w⟩).trans (level_matrix h U τ k.val)

private theorem mass_bounds (h : J → ℝ) (τ : ℝ) (K : ℕ) :
    1 ≤ coefficientMass (taylorWordCoefficient h τ (K := K)) ∧
    coefficientMass (taylorWordCoefficient h τ (K := K)) ≤ Real.exp (taylorLambda h * |τ|) := by
  have hn : 0 ≤ taylorLambda h * |τ| :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  rw [coefficient_mass, taylorS0]
  refine ⟨?_, Real.sum_le_exp_of_nonneg hn _⟩
  have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  simpa using Finset.single_le_sum
    (f := fun k => (taylorLambda h * |τ|) ^ k / k.factorial)
    (fun k _ => div_nonneg (pow_nonneg hn k) (by positivity)) h0

private theorem add_qubit {S : Type} [Fintype S] [DecidableEq S]
    {P : Matrix I I ℂ} {W : Matrix S S ℂ} {R : Matrix S I ℂ} {s : ℝ}
    (enc : BlockEncoding P W R R s 0) (hs : s ≤ 2) :
    let B := TensorGate (scaleEightRotation (s / 2)) W
    let F := scaleEightFrame R
    BlockEncoding P B F F 2 0 ∧ compress F B F = (1 / 2 : ℂ) • P := by
  intro B F
  have hr := scaleEightRotation_unitary (s / 2)
    (abs_le.mpr ⟨by linarith [enc.normalization_pos], by linarith⟩)
  have raw : P = s • compress R W R :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm enc.error_le (norm_nonneg _)))
  have corrected : compress F B F = (1 / 2 : ℂ) • P := by
    unfold F B
    rw [scaleEightFrame_compress, raw, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    change ((s / 2 : ℝ) : ℂ) • compress R W R = (1 / 2 * (s : ℂ)) • compress R W R
    congr 1
    push_cast
    ring
  have hf := scaleEightFrame_isometry R enc.left_isometry
  refine ⟨⟨tensorGate_unitary hr enc.unitary, hf, hf, by norm_num, le_rfl, ?_⟩, corrected⟩
  rw [corrected, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  norm_num

/-- For a full or short segment, the actual prepare-select-unprepare unitary on
ordinary words encodes the Taylor polynomial at scale `s`. A single qubit with
zero-to-zero amplitude `s/2` changes the scale to two. The corrected block agrees
with the compression of the routed Taylor circuit, which uses two padding labels.
Only the compressed actions are identified. -/
theorem compensated_encoding [DecidableEq J] (h : J → ℝ) (U : J → Matrix I I ℂ)
    (j₀ : J) (τ : ℝ) (K : ℕ) (hU : ∀ j, U j ∈ unitaryGroup I ℂ)
    (hτ : taylorLambda h * |τ| ≤ Real.log 2) :
    let c := taylorWordCoefficient h τ (K := K)
    let A := fun w : Σ k : Fin (K + 1), Fin k.val → J => (List.ofFn fun i => U (w.2 i)).prod
    let z : Σ k : Fin (K + 1), Fin k.val → J := ⟨0, taylorEmptyWord J⟩
    let P := Polynomial.aeval (∑ j, (h j : ℂ) • U j) (exponentialTaylorPolynomial τ (K + 1))
    let W := coefficientLCUUnitary c A z
    let R := prepareLift (I := I) (Ket z)
    let s := taylorS0 h τ K
    let B := TensorGate (scaleEightRotation (s / 2)) W
    let F := scaleEightFrame R
    BlockEncoding P W R R s 0 ∧ BlockEncoding P B F F 2 0 ∧
    compress F B F = compress (taylorFrame j₀ K)
      (evaluate (taylorQuery U K) (taylorLCUWord h j₀ τ K)) (taylorFrame j₀ K) := by
  intro c A z P W R s B F
  have pos : 0 < coefficientMass c := zero_lt_one.trans_le (mass_bounds h τ K).1
  have raw : BlockEncoding P W R R s 0 := by
    have enc := coefficientLCUUnitary_blockEncoding c A z pos
      (fun w => letters_unitary U hU w.2)
    rw [(finite_prefix h U τ K).2.2, coefficient_mass] at enc
    exact enc
  obtain ⟨hB, corner⟩ := add_qubit raw (taylorS0_le_two_ln2 h τ K hτ)
  exact ⟨raw, hB, corner.trans (taylor_actual_lcu_corner_polynomial_ln2 h U j₀ τ K hU hτ).symm⟩

private theorem segments {Λ t : ℝ} (hΛ : 0 < Λ) (ht : 0 < t) :
    let x := Λ * t / Real.log 2
    let r := ⌈x⌉₊
    let q := ⌊x⌋₊
    let u := Real.log 2 / Λ
    let v := t - q * u
    0 < r ∧ 0 < u ∧ Λ * u = Real.log 2 ∧ 0 ≤ v ∧ Λ * v < Real.log 2 ∧
      r = q + if v = 0 then 0 else 1 := by
  intro x r q u v
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 < x := by unfold x; positivity
  have hu : 0 < u := by unfold u; positivity
  have hmul : Λ * u = Real.log 2 := mul_div_cancel₀ _ hΛ.ne'
  have htime : x * u = t := by
    unfold x u
    field_simp
  have lo : (q : ℝ) ≤ x := Nat.floor_le hx.le
  have hi : x < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv : v = (x - q) * u := by rw [sub_mul, htime]
  refine ⟨Nat.ceil_pos.mpr hx, hu, hmul, (mul_nonneg (sub_nonneg.mpr lo) hu.le).trans hv.ge,
    ?_, ?_⟩
  · rw [hv, mul_left_comm, hmul]
    exact mul_lt_of_lt_one_left hl (by linarith)
  · by_cases hz : v = 0
    · have eq : x = q := sub_eq_zero.mp ((mul_eq_zero.mp (hv.symm.trans hz)).resolve_right hu.ne')
      rw [ite_eq_left hz, add_zero]
      unfold r
      rw [eq, Nat.ceil_natCast]
    · have hlt : (q : ℝ) < x := lt_of_le_of_ne lo (by
        intro he
        apply hz
        rw [hv, he, sub_self, zero_mul])
      rw [ite_eq_right hz]
      apply (Nat.ceil_eq_iff (Nat.succ_ne_zero q)).mpr
      rw [Nat.succ_sub_one, Nat.cast_succ]
      exact ⟨hlt, hi.le⟩

private theorem dyadic_budget {a : ℝ} :
    let m := Nat.clog 2 ⌈a⌉₊
    a ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ max 1 (2 * a) := by
  intro m
  have h := Nat.le_pow_clog (by decide : 1 < 2) ⌈a⌉₊
  refine ⟨(Nat.le_ceil a).trans (by exact_mod_cast h), ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  have hlarge : 1 < ⌈a⌉₊ := by
    by_contra! hl
    exact hm (Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by simpa using hl)))
  have hprev : (2 : ℝ) ^ m.pred < a := by
    have hs := Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlarge)
    exact_mod_cast hs
  apply le_max_of_le_right
  rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hm), pow_succ]
  linarith

private theorem full_mass {r m : ℕ} {ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hm : 2 * (r : ℝ) / ε ≤ (2 : ℝ) ^ m) :
    let K := factorialTaylorCutoff m
    |(∑ k ∈ Finset.range (K + 1), Real.log 2 ^ k / k.factorial) - 2| ≤ ε / r ∧
    2 / ((K + 1).factorial : ℝ) ≤ ε / r ∧
    (∑' j, Real.log 2 ^ (K + 1 + j) / (K + 1 + j).factorial) ≤ ε / r := by
  intro K
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  obtain ⟨h₀, h₁⟩ := log_two_mem_unit_interval
  have hf : (2 : ℝ) ^ m ≤ (K + 1).factorial := by
    exact_mod_cast (factorial_taylor_native_cutoff_and_rate.1 m).1
  have hfine : 2 / ((K + 1).factorial : ℝ) ≤ ε / r :=
    (div_le_div_iff₀ (by positivity) hr').mpr ((div_le_iff₀' he).mp (hm.trans hf))
  have budget : 2 * Real.log 2 ^ (K + 1) / (K + 1).factorial ≤ ε / r :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ h₀ h₁)) (by positivity)) hfine
  have htail := source_equation19 K ε r budget
  refine ⟨?_, hfine, htail⟩
  have hm' := source_equation19_eq_full_sub_partial K
  have htwo : (∑' k : ℕ, Real.log 2 ^ k / k.factorial) = 2 := by
    rw [(NormedSpace.expSeries_div_hasSum_exp (Real.log 2)).tsum_eq, ← Real.exp_eq_exp_ℝ,
      Real.exp_log (by norm_num)]
  rw [htwo] at hm'
  simp only [Nat.add_comm _ (K + 1)] at hm'
  have hp := Real.sum_le_exp_of_nonneg h₀ (K + 1)
  rw [Real.exp_log (by norm_num)] at hp
  rw [abs_of_nonpos (sub_nonpos.mpr hp), neg_sub, hm']
  exact htail

/-- Use `q` full segments of duration `u` and one more segment precisely when the
remaining time `v` is nonzero. The full segments have scaled duration `log 2`.
At the displayed factorial cutoff their unpadded mass differs from two by at most
`ε / r`. The remaining segment has mass strictly below two, so the one-qubit
correction in `compensated_encoding` applies. The same `K` meets both the
factorial error budget and the scalar tail bound in Eq. (19).

Here `Λ` is the sum of absolute coefficient values, equal to the sum of the
nonnegative weights in [BerryEtAl2015Taylor]. The two power-of-two bounds
relate the cutoff parameter `m` in Eq. (18) to `r / ε`. -/
theorem segment_normalization (h : J → ℝ) (t ε : ℝ) (hΛ : 0 < taylorLambda h)
    (ht : 0 < t) (he : 0 < ε) :
    let Λ := taylorLambda h
    let r := ⌈Λ * t / Real.log 2⌉₊
    let q := ⌊Λ * t / Real.log 2⌋₊
    let u := Real.log 2 / Λ
    let v := t - q * u
    let m := Nat.clog 2 ⌈2 * (r : ℝ) / ε⌉₊
    let K := factorialTaylorCutoff m
    let s := fun τ => coefficientMass (taylorWordCoefficient h τ (K := K))
    0 < r ∧ 0 < u ∧ Λ * u = Real.log 2 ∧ 0 ≤ v ∧ Λ * v < Real.log 2 ∧
    (q : ℝ) * u + v = t ∧ r = q + (if v = 0 then 0 else 1) ∧
    2 * (r : ℝ) / ε ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ max 1 (4 * r / ε) ∧
    s u = ∑ k ∈ Finset.range (K + 1), Real.log 2 ^ k / k.factorial ∧
    |s u - 2| ≤ ε / r ∧ 1 ≤ s v ∧ s v < 2 ∧
    2 / ((K + 1).factorial : ℝ) ≤ ε / r ∧
    (∑' j, Real.log 2 ^ (K + 1 + j) / (K + 1 + j).factorial) ≤ ε / r := by
  intro Λ r q u v m K s
  obtain ⟨hr, hu, hfull, hv, hshort, count⟩ := segments hΛ ht
  obtain ⟨hlo, hhi⟩ := dyadic_budget (a := 2 * (r : ℝ) / ε)
  have mass : s u = ∑ k ∈ Finset.range (K + 1), Real.log 2 ^ k / k.factorial := by
    unfold s
    rw [coefficient_mass, taylorS0, abs_of_pos hu, hfull]
  obtain ⟨herr, hfine, htail⟩ := full_mass hr he hlo
  refine ⟨hr, hu, hfull, hv, hshort, add_sub_cancel _ _, count, hlo, ?_, mass, ?_,
    (mass_bounds h v K).1, ?_, hfine, htail⟩
  · exact hhi.trans_eq (by rw [show 2 * (2 * (r : ℝ) / ε) = 4 * r / ε by ring])
  · rw [mass]
    exact herr
  · apply lt_of_le_of_lt (mass_bounds h v K).2
    rw [abs_of_nonneg hv]
    exact (Real.exp_lt_exp.mpr hshort).trans_eq (Real.exp_log (by norm_num))

private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

-- Convert the integer precision of the factorial search to natural logarithms.
private theorem log_parameters {x : ℝ} {m : ℕ} (hx : 12 ≤ x) (hm : 2 ≤ m)
    (lo : x ≤ (2 : ℝ) ^ m) (hi : (2 : ℝ) ^ m ≤ 12 * x) :
    0 < Real.log (Real.log x) ∧ (m : ℝ) ≤ 4 * Real.log x ∧
      Real.log (Real.log x) ≤ 2 * (Nat.log 2 m : ℝ) := by
  have hp : 0 < x := by linarith
  have hhalf := half_le_log_two
  have hone : Real.log 2 ≤ 1 := log_two_mem_unit_interval.2
  have hlog : 1 < Real.log x := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 3 ≤ x by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith
  refine ⟨Real.log_pos hlog, ?_, ?_⟩
  · have h := Real.log_le_log (by positivity) (hi.trans (mul_le_mul_of_nonneg_right hx hp.le))
    rw [Real.log_pow, Real.log_mul hp.ne' hp.ne'] at h
    linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) m)]
  · have h := Real.log_le_log hp lo
    rw [Real.log_pow] at h
    have hbase : Real.log x ≤ m := h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hone)
    let l := Nat.log 2 m
    have hpow : (m : ℝ) ≤ 2 ^ (l + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    have hloglog := Real.log_le_log (by linarith : 0 < Real.log x) (hbase.trans hpow)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hloglog
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hm
    exact hloglog.trans ((mul_le_of_le_one_right (by positivity) hone).trans (by
      change (l : ℝ) + 1 ≤ 2 * l
      linarith))

/-- The cutoff in `segment_normalization` satisfies Eq. (18) for `T ≥ 1` and sufficiently
large `x = T / ε`. The number `r` counts all segments, including a possible shorter
one at the end. Both constants are independent of `T` and `ε`. -/
theorem segment_cutoff_rate :
    ∃ C x₀ : ℝ, 0 < C ∧ 12 ≤ x₀ ∧ ∀ (T ε : ℝ), 1 ≤ T → 0 < ε →
      let x := T / ε
      let r := ⌈T / Real.log 2⌉₊
      let m := Nat.clog 2 ⌈2 * (r : ℝ) / ε⌉₊
      let K := factorialTaylorCutoff m
      x₀ ≤ x → T ≤ r ∧ (r : ℝ) ≤ 3 * T ∧ 0 < Real.log (Real.log x) ∧
        (K : ℝ) ≤ C * Real.log x / Real.log (Real.log x) := by
  obtain ⟨C, m₀, hC, hm₀, rate⟩ := LogLogCutoff.source_equation18
  refine ⟨8 * (C : ℝ), max 12 ((2 : ℝ) ^ m₀), by positivity, le_max_left _ _, ?_⟩
  intro T ε hT he x r m K hx
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hleft : T ≤ r :=
    (le_div_self hT'.le hp log_two_mem_unit_interval.2).trans (Nat.le_ceil _)
  have hright : (r : ℝ) ≤ 3 * T := by
    have h : T / Real.log 2 ≤ 2 * T := by
      apply (div_le_iff₀ hp).mpr
      have hc : 1 ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
      linarith [mul_le_mul_of_nonneg_left hc hT'.le]
    have hr := Nat.ceil_lt_add_one (div_nonneg hT'.le hp.le)
    unfold r
    linarith
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
  obtain ⟨ha, hb⟩ := dyadic_budget (a := 2 * (r : ℝ) / ε)
  have lower : x ≤ (2 : ℝ) ^ m :=
    le_trans (div_le_div_of_nonneg_right (by linarith : T ≤ 2 * r) he.le) ha
  have upper : (2 : ℝ) ^ m ≤ 12 * x := by
    apply hb.trans
    refine max_le (by linarith) ?_
    unfold x
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have hm : m₀ ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hx₂.trans lower)
  obtain ⟨hpos, hbound, hlog⟩ := log_parameters hx₁ (hm₀.trans hm) lower upper
  have hl : (0 : ℝ) < Nat.log 2 m := by linarith
  have hk : (K : ℝ) * (Nat.log 2 m : ℝ) ≤ C * (m : ℝ) := (le_div_iff₀ hl).mp (rate m hm)
  refine ⟨hleft, hright, hpos, (le_div_iff₀ hpos).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) C)]

end Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries
