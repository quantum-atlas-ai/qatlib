/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Norms.SchattenDiamond.SchattenNorm.RectangularNorm

/-!
# Trace duality for rectangular Schatten norms

Hölder bounds the trace pairing on conjugate Schatten balls. A diagonal witness in
singular-vector coordinates attains the bound, including at the trace and operator norm
endpoints. Compressing a square witness gives an attaining rectangular witness, from
which the triangle inequality follows for every exponent.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Foundations.SchattenDiamond.SchattenNorm

variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- A conjugate pair of Schatten exponents bounds the absolute trace pairing. -/
theorem norm_trace_pairing_le (p q : Exponent) (h : p.reciprocal + q.reciprocal = 1)
    (A B : Matrix M N ℂ) :
    ‖Matrix.trace (Bᴴ * A)‖ ≤ schattenNorm p A * schattenNorm q B := by
  have hm := schattenNorm_mul_le .one q p Bᴴ A (by
    simpa [Exponent.one, Exponent.reciprocal, add_comm] using h.symm)
  rw [schattenNorm_one, schattenNorm_conjTranspose, mul_comm] at hm
  exact (Matrix.abs_trace_le_traceNorm _).trans hm

/-- Two real diagonals in the same singular-vector coordinates pair by their scalar dot product. -/
private theorem trace_pairing_diagonal (U V : Matrix.unitaryGroup N ℂ) (s t : N → ℝ) :
    Matrix.trace ((U.val * Matrix.diagonal (fun i => (t i : ℂ)) * V.valᴴ)ᴴ *
        (U.val * Matrix.diagonal (fun i => (s i : ℂ)) * V.valᴴ)) =
      ((∑ i, t i * s i : ℝ) : ℂ) := by
  have hU := ((Matrix.mem_unitaryGroup_iff_isometry U.val).mp U.prop).1
  have hV := ((Matrix.mem_unitaryGroup_iff_isometry V.val).mp V.prop).1
  let T := Matrix.diagonal fun i => (t i : ℂ)
  let S := Matrix.diagonal fun i => (s i : ℂ)
  have hT : Tᴴ = T := by
    dsimp only [T]
    rw [Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  change ((U.val * T * V.valᴴ)ᴴ * (U.val * S * V.valᴴ)).trace = _
  rw [show (U.val * T * V.valᴴ)ᴴ * (U.val * S * V.valᴴ) = V.val * (T * S) * V.valᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, hU, one_mul]]
  change (V.val * (Matrix.diagonal _ * Matrix.diagonal _) * V.valᴴ).trace = _
  rw [Matrix.trace_mul_cycle, hV, one_mul, Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace]

/-- The dual unit ball contains an attaining witness for a matrix with nonnegative diagonal. -/
private theorem diagonal_dual_witness (p q : Exponent)
    (h : p.reciprocal + q.reciprocal = 1) (s : N → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∃ t : N → ℝ, (∀ i, 0 ≤ t i) ∧
      schattenNorm q (Matrix.diagonal fun i => (t i : ℂ)) ≤ 1 ∧
      ∑ i, t i * s i = schattenNorm p (Matrix.diagonal fun i => (s i : ℂ)) := by
  classical
  cases p with
  | infinity =>
    cases q with
    | infinity => norm_num [Exponent.reciprocal] at h
    | finite q hq =>
      have he : q = 1 := inv_injective (by simpa [Exponent.reciprocal] using h)
      subst q
      cases isEmpty_or_nonempty N with
      | inl hN =>
        let := hN
        refine ⟨0, fun _ => le_rfl, ?_, ?_⟩
        · rw [schattenNorm_empty _ _ (.inr hN)]
          exact zero_le_one
        · rw [schattenNorm_empty _ _ (.inr hN)]
          simp
      | inr hN =>
        let := hN
        obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖(s i : ℂ)‖)
        let t : N → ℝ := fun i => if i = j then 1 else 0
        have ht : ∀ i, 0 ≤ t i := by
          intro i
          dsimp only [t]
          split <;> positivity
        refine ⟨t, ht, ?_, ?_⟩
        · rw [schattenNorm_diagonal _ _ _ ht]
          simp [t]
        · have hn : ‖(fun i => (s i : ℂ))‖ = ‖(s j : ℂ)‖ := by
            apply le_antisymm _ (norm_le_pi_norm _ j)
            refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => ?_)
            rw [hj]
            exact le_ciSup (f := fun i : N => ‖(s i : ℂ)‖) (Finite.bddAbove_range _) i
          rw [schattenNorm_infinity, Matrix.l2_opNorm_diagonal, hn]
          simp [t, abs_of_nonneg (hs j), ite_mul]
  | finite p hp =>
    cases q with
    | infinity =>
      have he : p = 1 := inv_injective (by simpa [Exponent.reciprocal] using h)
      subst p
      refine ⟨fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
      · rw [schattenNorm_infinity, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simp)
      · simp [schattenNorm_diagonal _ _ _ hs]
    | finite q hq =>
      change p⁻¹ + q⁻¹ = 1 at h
      have hp₀ : 0 < p := by linarith
      have hq₀ : 0 < q := by linarith
      have hqinv : 0 < q⁻¹ := inv_pos.mpr hq₀
      have hp₁ : 0 < p - 1 := by
        rcases hp.eq_or_lt with he | he
        · subst p
          simp at h
          linarith
        · linarith
      have hprod : (p - 1) * q = p := by
        field_simp [hp₀.ne', hq₀.ne'] at h
        nlinarith
      let S : ℝ := ∑ i, s i ^ p
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _
      rw [schattenNorm_diagonal _ _ _ hs]
      change ∃ t : N → ℝ, (∀ i, 0 ≤ t i) ∧
        schattenNorm (.finite q hq) (Matrix.diagonal fun i => (t i : ℂ)) ≤ 1 ∧
        ∑ i, t i * s i = S ^ p⁻¹
      rcases hS.eq_or_lt with hzero | hpos
      · refine ⟨0, fun _ => le_rfl, ?_, ?_⟩
        · simp
        · simp [← hzero, Real.zero_rpow (inv_ne_zero hp₀.ne')]
      · let C := S ^ q⁻¹
        have hC : 0 < C := Real.rpow_pos_of_pos hpos _
        let t : N → ℝ := fun i => s i ^ (p - 1) / C
        have ht : ∀ i, 0 ≤ t i := fun i => div_nonneg (Real.rpow_nonneg (hs i) _) hC.le
        refine ⟨t, ht, ?_, ?_⟩
        · rw [schattenNorm_diagonal _ _ _ ht]
          have hterm (i : N) : t i ^ q = s i ^ p / C ^ q := by
            change (s i ^ (p - 1) / C) ^ q = _
            rw [Real.div_rpow (Real.rpow_nonneg (hs i) _) hC.le,
              ← Real.rpow_mul (hs i), hprod]
          have hsum : ∑ i, t i ^ q = 1 := by
            simp_rw [hterm, ← Finset.sum_div]
            change S / C ^ q = 1
            rw [show C ^ q = S by
              rw [← Real.rpow_mul hS, inv_mul_cancel₀ hq₀.ne', Real.rpow_one],
              div_self hpos.ne']
          rw [hsum, Real.one_rpow]
        · have hterm (i : N) : t i * s i = s i ^ p / C := by
            have hm := Real.rpow_add_of_nonneg (hs i) hp₁.le (zero_le_one : (0 : ℝ) ≤ 1)
            rw [sub_add_cancel, Real.rpow_one] at hm
            simp only [t, div_mul_eq_mul_div, ← hm]
          simp_rw [hterm, ← Finset.sum_div]
          change S / S ^ q⁻¹ = S ^ p⁻¹
          calc
            S / S ^ q⁻¹ = S ^ (1 - q⁻¹) := by rw [Real.rpow_sub hpos, Real.rpow_one]
            _ = S ^ p⁻¹ := by
              congr 1
              linarith

/-- A square matrix has an attaining dual witness obtained from its singular value decomposition. -/
private theorem square_dual_witness (p q : Exponent) (h : p.reciprocal + q.reciprocal = 1)
    (A : Matrix N N ℂ) :
    ∃ B : Matrix N N ℂ, schattenNorm q B ≤ 1 ∧ ‖Matrix.trace (Bᴴ * A)‖ = schattenNorm p A := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_svd_sqrt_eigenvalues A
  change A = U.val * Matrix.diagonal (fun i => (gramSingularValues A i : ℂ)) * V.valᴴ at hA
  set s := gramSingularValues A
  have hs : ∀ i, 0 ≤ s i := fun _ => Real.sqrt_nonneg _
  obtain ⟨t, ht, hb, hpair⟩ := diagonal_dual_witness p q h s hs
  refine ⟨U.val * Matrix.diagonal (fun i => (t i : ℂ)) * V.valᴴ, ?_, ?_⟩
  · rwa [schattenNorm_unitary]
  · conv_lhs => rw [hA]
    conv_rhs => rw [hA, schattenNorm_unitary]
    rw [trace_pairing_diagonal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hs i))]
    exact hpair

/-- For conjugate exponents, the rectangular trace-pairing supremum is attained on the dual
unit ball. The ball includes zero and the result holds even in empty dimensions. -/
theorem schattenNorm_trace_dual (p q : Exponent) (h : p.reciprocal + q.reciprocal = 1)
    (A : Matrix M N ℂ) :
    IsGreatest {x : ℝ | ∃ B : Matrix M N ℂ, schattenNorm q B ≤ 1 ∧
      ‖Matrix.trace (Bᴴ * A)‖ = x} (schattenNorm p A) := by
  refine ⟨?_, ?_⟩
  · let U := coordM (M := M) (N := N) (K := PEmpty)
    let V := coordN (M := M) (N := N) (K := PEmpty)
    have hU : Uᴴ * U = 1 := coordM_iso
    have hV : Vᴴ * V = 1 := coordN_iso
    obtain ⟨C, hC, heq⟩ := square_dual_witness p q h (embed U V A)
    refine ⟨Uᴴ * C * V, ?_, ?_⟩
    · have hu : ‖Uᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact isometry_norm_le U hU
      have hv := isometry_norm_le V hV
      calc
        _ ≤ schattenNorm q (Uᴴ * C) * ‖V‖ :=
          schattenNorm_mul_le q q .infinity _ _ (by simp [Exponent.reciprocal])
        _ ≤ (‖Uᴴ‖ * schattenNorm q C) * ‖V‖ :=
          mul_le_mul_of_nonneg_right
            (schattenNorm_mul_le q .infinity q _ _ (by simp [Exponent.reciprocal])) (norm_nonneg _)
        _ ≤ 1 := by
          simpa using mul_le_mul
            (by simpa using mul_le_mul hu hC (schattenNorm_nonneg q C) zero_le_one)
            hv (norm_nonneg V) zero_le_one
    · rw [← schattenNorm_embed p U V hU hV A, ← heq]
      congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, embed]
      rw [show (Vᴴ * (Cᴴ * U)) * A = Vᴴ * (Cᴴ * U * A) by simp [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
  · rintro _ ⟨B, hB, rfl⟩
    exact (norm_trace_pairing_le p q h A B).trans
      (by simpa using mul_le_mul_of_nonneg_left hB (schattenNorm_nonneg p A))

/-- Every Schatten exponent has a conjugate exponent in the same range. -/
theorem Exponent.exists_conjugate (p : Exponent) :
    ∃ q : Exponent, p.reciprocal + q.reciprocal = 1 := by
  cases p with
  | infinity => exact ⟨.one, by simp [Exponent.one, Exponent.reciprocal]⟩
  | finite p hp =>
    rcases hp.eq_or_lt with he | he
    · subst p
      exact ⟨.infinity, by simp [Exponent.reciprocal]⟩
    · have h₀ : 0 < 1 - p⁻¹ := by
        have := (inv_lt_one₀ (by linarith : 0 < p)).2 he
        linarith
      have h₁ : 1 - p⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (by linarith))
      exact ⟨.finite (1 - p⁻¹)⁻¹ ((one_le_inv₀ h₀).2 h₁), by
        simp only [Exponent.reciprocal, inv_inv]
        ring⟩

/-- Every rectangular Schatten norm satisfies the triangle inequality. -/
theorem schattenNorm_add_le (p : Exponent) (A B : Matrix M N ℂ) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  obtain ⟨q, hq⟩ := p.exists_conjugate
  obtain ⟨C, hC, he⟩ := (schattenNorm_trace_dual p q hq (A + B)).1
  rw [← he, Matrix.mul_add, Matrix.trace_add]
  apply (norm_add_le _ _).trans
  exact add_le_add
    ((schattenNorm_trace_dual p q hq A).2 ⟨C, hC, rfl⟩)
    ((schattenNorm_trace_dual p q hq B).2 ⟨C, hC, rfl⟩)

/-- Scaling a matrix scales every Schatten norm by the modulus of the scalar. -/
theorem schattenNorm_smul (p : Exponent) (z : ℂ) (A : Matrix M N ℂ) :
    schattenNorm p (z • A) = ‖z‖ * schattenNorm p A := by
  obtain ⟨q, hq⟩ := p.exists_conjugate
  have hpair (B : Matrix M N ℂ) :
      ‖Matrix.trace (Bᴴ * (z • A))‖ = ‖z‖ * ‖Matrix.trace (Bᴴ * A)‖ := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
  apply le_antisymm
  · obtain ⟨B, hB, he⟩ := (schattenNorm_trace_dual p q hq (z • A)).1
    rw [← he, hpair]
    exact mul_le_mul_of_nonneg_left
      ((schattenNorm_trace_dual p q hq A).2 ⟨B, hB, rfl⟩) (norm_nonneg _)
  · obtain ⟨B, hB, he⟩ := (schattenNorm_trace_dual p q hq A).1
    exact (schattenNorm_trace_dual p q hq (z • A)).2 ⟨B, hB, by rw [hpair, he]⟩

/-- A rectangular matrix has Schatten norm zero exactly when every entry is zero. -/
@[simp] theorem schattenNorm_eq_zero (p : Exponent) (A : Matrix M N ℂ) :
    schattenNorm p A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ schattenNorm_zero p⟩
  obtain ⟨q, hq⟩ := p.exists_conjugate
  have htr := norm_trace_pairing_le p q hq A A
  rw [h, zero_mul, norm_le_zero_iff] at htr
  have h₂ := schattenNorm_even_moment A 1 (by decide)
  have hnorm : schattenNorm .two A ^ 2 = 0 := by
    simpa [Exponent.two, htr] using h₂
  rw [schattenNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : M) _ =>
    Finset.sum_nonneg fun (j : N) _ => sq_nonneg ‖A i j‖)).mp hnorm
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖A i k‖)).mp
    (hrow i (Finset.mem_univ _)) j (Finset.mem_univ _)
  simpa using hij

/-- The Schatten norm of a finite sum is bounded by the sum of the individual norms. -/
theorem schattenNorm_sum_le {ι : Type*} (p : Exponent) (s : Finset ι)
    (A : ι → Matrix M N ℂ) :
    schattenNorm p (∑ i ∈ s, A i) ≤ ∑ i ∈ s, schattenNorm p (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (schattenNorm_add_le p (A i) _).trans (add_le_add le_rfl ih)

/-- A Schur symbol presented as a finite sum of row-column products acts on every Schatten
space with a uniform bound given by the sum of the products of the factor sup norms. -/
theorem schattenNorm_schur_factorization_le {ι : Type*} (p : Exponent) (s : Finset ι)
    (u : ι → M → ℂ) (v : ι → N → ℂ) :
    ∀ A : Matrix M N ℂ,
      schattenNorm p (fun i j => (∑ a ∈ s, u a i * v a j) * A i j) ≤
        (∑ a ∈ s, ‖u a‖ * ‖v a‖) * schattenNorm p A := by
  intro A
  have he : (fun i j => (∑ a ∈ s, u a i * v a j) * A i j) =
      ∑ a ∈ s, rowColumnSchur (u a) (v a) A := by
    ext i j
    simp [rowColumnSchur, Matrix.sum_apply, Finset.sum_mul]
  rw [he, Finset.sum_mul]
  exact (schattenNorm_sum_le p s _).trans
    (Finset.sum_le_sum fun a _ => schattenNorm_rowColumnSchur_le p (u a) (v a) A)

end Qatlib.Foundations.SchattenDiamond.SchattenNorm
