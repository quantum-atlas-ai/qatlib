/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AnyCircuit08.MainResults.Basic
public import Qatlib.Papers.AnyCircuit08.MainResults.MomentBounds
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Fourier block witnesses for pseudo-dispersion

[HallgrenHarrow2008], Theorem 11, chooses an auxiliary vector for each representation
row. Independent uniform fourth roots of unity give the second and fourth moment
bounds needed for the choice. This yields the source `1 / sqrt 2` constant from
unitarity of each representation matrix and the normalized Fourier coefficients.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Papers.AnyCircuit08.MainResults

namespace Qatlib.Papers.AnyCircuit08.MainResults

/-- The four equally weighted complex phases used in the moment calculation. -/
private def phase (q : Fin 4) : ℂ := ![1, -1, Complex.I, -Complex.I] q

/-- Each of the four phases has norm one. -/
private theorem norm_phase (q : Fin 4) : ‖phase q‖ = 1 := by
  fin_cases q <;> simp [phase]

/-- An average over all length-`d` strings of independent phases. -/
private noncomputable def phaseAverage (d : ℕ) (F : (Fin d → Fin 4) → ℝ) : ℝ :=
  (∑ ω, F ω) / (4 : ℝ) ^ d

/-- The phase average can be taken first over the head digit and then over the tail. -/
private theorem phase_average_cons (d : ℕ) (F : (Fin (d + 1) → Fin 4) → ℝ) :
    phaseAverage (d + 1) F =
      phaseAverage d (fun ω => (∑ q : Fin 4, F (Fin.cons q ω)) / 4) := by
  unfold phaseAverage
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 4))]
  simp only [Fintype.sum_prod_type, ← Finset.sum_div, pow_succ]
  rw [Finset.sum_comm, div_div, mul_comm (4 : ℝ)]
  rfl

/-- A phase average preserves constant functions. -/
private theorem phase_average_const (d : ℕ) (c : ℝ) : phaseAverage d (fun _ => c) = c := by
  simp only [phaseAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- A phase average distributes over pointwise addition. -/
private theorem phase_average_add (d : ℕ) (F H : (Fin d → Fin 4) → ℝ) :
    phaseAverage d (fun ω => F ω + H ω) = phaseAverage d F + phaseAverage d H := by
  simp only [phaseAverage, Finset.sum_add_distrib, add_div]

/-- A scalar can be moved outside a phase average. -/
private theorem phase_average_mul (d : ℕ) (c : ℝ) (F : (Fin d → Fin 4) → ℝ) :
    phaseAverage d (fun ω => c * F ω) = c * phaseAverage d F := by
  simp only [phaseAverage, ← Finset.mul_sum, mul_div_assoc]

/-- Adding one independent phase adds the squared norms in expectation. -/
private theorem one_phase_second (a b : ℂ) :
    (∑ q : Fin 4, ‖a + phase q * b‖ ^ 2) / 4 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp [Fin.sum_univ_four, phase, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im]
  ring

/-- The fourth-moment cross term for one independent phase has coefficient four. -/
private theorem one_phase_fourth (a b : ℂ) :
    (∑ q : Fin 4, ‖a + phase q * b‖ ^ 4) / 4 =
      ‖a‖ ^ 4 + 4 * ‖b‖ ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 4 := by
  have hpow (z : ℂ) : ‖z‖ ^ 4 = Complex.normSq z ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.sq_norm]
  simp [Fin.sum_univ_four, phase, hpow, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im]
  ring

/-- The randomly phased contraction of a finite complex vector. -/
private noncomputable def phaseSum {d : ℕ} (v : Fin d → ℂ) (ω : Fin d → Fin 4) : ℂ :=
  ∑ j, phase (ω j) * v j

/-- The contraction of a cons tape is its tail contraction plus its first summand. -/
private theorem phase_sum_cons {d : ℕ} (v : Fin (d + 1) → ℂ) (ω : Fin d → Fin 4) (q : Fin 4) :
    phaseSum v (Fin.cons q ω) = phaseSum (fun j => v j.succ) ω + phase q * v 0 := by
  simp only [phaseSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ac_rfl

/-- Independent phases give second moment equal to the squared Euclidean norm. -/
private theorem phase_sum_second (d : ℕ) (v : Fin d → ℂ) :
    phaseAverage d (fun ω => ‖phaseSum v ω‖ ^ 2) = ∑ j, ‖v j‖ ^ 2 := by
  induction d with
  | zero => simp [phaseAverage, phaseSum]
  | succ d ih =>
    rw [phase_average_cons, Fin.sum_univ_succ]
    simp_rw [phase_sum_cons, one_phase_second]
    rw [phase_average_add, phase_average_const, ih]
    ac_rfl

/-- Independent phases give a fourth moment at most twice the squared second moment. -/
private theorem phase_sum_fourth (d : ℕ) (v : Fin d → ℂ) :
    phaseAverage d (fun ω => ‖phaseSum v ω‖ ^ 4) ≤ 2 * (∑ j, ‖v j‖ ^ 2) ^ 2 := by
  induction d with
  | zero => simp [phaseAverage, phaseSum]
  | succ d ih =>
    rw [phase_average_cons, Fin.sum_univ_succ]
    simp_rw [phase_sum_cons, one_phase_fourth]
    rw [phase_average_add, phase_average_add, phase_average_mul, phase_average_const,
      phase_sum_second]
    let s : ℝ := ∑ j : Fin d, ‖v j.succ‖ ^ 2
    calc
      _ ≤ 2 * s ^ 2 + 4 * ‖v 0‖ ^ 2 * s + ‖v 0‖ ^ 4 :=
        add_le_add (add_le_add (ih (fun j => v j.succ)) le_rfl) le_rfl
      _ ≤ 2 * (‖v 0‖ ^ 2 + s) ^ 2 := by nlinarith [sq_nonneg (‖v 0‖ ^ 2)]

/-- A unit vector has phased contraction with expected modulus at least `1 / sqrt 2`. -/
private theorem phase_first_moment (d : ℕ) (v : Fin d → ℂ) (hv : IsUnitVector v) :
    1 / Real.sqrt 2 ≤ phaseAverage d (fun ω => ‖phaseSum v ω‖) := by
  let p : (Fin d → Fin 4) → ℝ := fun _ => ((4 : ℝ) ^ d)⁻¹
  have hp (F : (Fin d → Fin 4) → ℝ) : (∑ ω, p ω * F ω) = phaseAverage d F := by
    rw [phaseAverage, div_eq_inv_mul, Finset.mul_sum]
  have h := weighted_l1_ge_sqrt p (fun ω => ‖phaseSum v ω‖)
    (fun _ => by dsimp [p]; positivity) (fun _ => norm_nonneg _)
  rw [hp, hp, hp, phase_sum_second, show (∑ j, ‖v j‖ ^ 2) = 1 from hv,
    Real.sqrt_one, mul_one] at h
  have h4 := phase_sum_fourth d v
  rw [show (∑ j, ‖v j‖ ^ 2) = 1 from hv] at h4
  norm_num at h4
  have hnon : 0 ≤ phaseAverage d (fun ω => ‖phaseSum v ω‖) := by
    unfold phaseAverage
    positivity
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) hnon)

/-- A single phase tape has large total contraction over any finite family of unit vectors. -/
private theorem phase_tape_exists {X : Type} [Fintype X] (d : ℕ) (v : X → Fin d → ℂ)
    (hv : ∀ x, IsUnitVector (v x)) :
    ∃ ω : Fin d → Fin 4,
      (Fintype.card X : ℝ) / Real.sqrt 2 ≤ ∑ x, ‖phaseSum (v x) ω‖ := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset X))
    (fun x _ => phase_first_moment d (v x) (hv x))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at h
  simp only [phaseAverage, ← Finset.sum_div] at h
  rw [Finset.sum_comm] at h
  apply exists_ge_of_average_ge (by simp)
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Every row of a unitary representation matrix has squared norm one. -/
private theorem unitary_row_norm {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
    IsUnitVector (fun j => U i j) := by
  have h := (Matrix.mem_unitaryGroup_iff.mp hU)
  have hi := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (A i i).re) h
  simpa [IsUnitVector, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.mul_re,
    Complex.sq_norm, Complex.normSq_apply] using hi

/-- Theorem 11 with dependent auxiliary coordinates. The Fourier coefficient normalization,
unitary representation matrices, and the dimension identity imply a witness for every
representation row and the stated logarithmic count of such rows. -/
theorem fourier_blocks_pseudo_dispersing {G : Type} [Group G] [Fintype G]
    {Irr : Type} [Fintype Irr] (D : GroupFourierData G Irr) (hG : 1 < Fintype.card G)
    (R : ∀ lam, G → Matrix (Fin (D.d lam)) (Fin (D.d lam)) ℂ)
    (hR : ∀ lam g, R lam g ∈ Matrix.unitaryGroup (Fin (D.d lam)) ℂ)
    (hU : ∀ lam i j g, D.U ⟨lam, i, j⟩ g =
      (Real.sqrt ((D.d lam : ℝ) / (Fintype.card G : ℝ)) : ℂ) * R lam g i j) :
    let α := Real.log (∑ lam, (D.d lam : ℝ)) / Real.log (Fintype.card G)
    1 / 2 ≤ α ∧
      (Fintype.card (Σ lam : Irr, Fin (D.d lam)) : ℝ) = (Fintype.card G : ℝ) ^ α ∧
      ∀ lam (i : Fin (D.d lam)), ∃ ψ : Fin (D.d lam) → ℂ, IsUnitVector ψ ∧
        (1 / Real.sqrt 2) * Real.sqrt (Fintype.card G) ≤ ∑ g, ‖∑ j, ψ j * D.U ⟨lam, i, j⟩ g‖ := by
  dsimp only
  have hN : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hG
  have hNp : (0 : ℝ) < (Fintype.card G : ℝ) := by linarith
  refine ⟨group_fourier_alpha_ge_half D hG, ?_, ?_⟩
  · have hIrr : Nonempty Irr := by
      by_contra! h
      have := D.sum_sq
      simp at this
      omega
    have hS : 0 < ∑ lam, (D.d lam : ℝ) := by
      apply Finset.sum_pos (fun lam _ => by exact_mod_cast D.d_pos lam) Finset.univ_nonempty
    rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_def_of_pos hNp]
    simp only [Fintype.card_fin]
    rw [show Real.log (Fintype.card G : ℝ) *
      (Real.log (∑ lam, (D.d lam : ℝ)) / Real.log (Fintype.card G)) =
        Real.log (∑ lam, (D.d lam : ℝ)) by field_simp [ne_of_gt (Real.log_pos hN)], Real.exp_log hS]
  · intro lam i
    let d := D.d lam
    let N := Fintype.card G
    let v : G → Fin d → ℂ := fun g j => R lam g i j
    have hd : (0 : ℝ) < d := by exact_mod_cast D.d_pos lam
    obtain ⟨ω, hω⟩ := phase_tape_exists d v (fun g => unitary_row_norm _ (hR lam g) i)
    let ψ : Fin d → ℂ := fun j => phase (ω j) / (Real.sqrt (d : ℝ) : ℂ)
    refine ⟨ψ, ?_, ?_⟩
    · unfold IsUnitVector
      simp only [ψ, norm_div, norm_phase, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, one_pow, Real.sq_sqrt hd.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      rfl
    · have hscale : (Real.sqrt ((d : ℝ) / N) : ℂ) / (Real.sqrt (d : ℝ) : ℂ) =
          (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_div, ← Complex.ofReal_inv, Real.sqrt_div hd.le]
        congr 1
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), ne_of_gt (Real.sqrt_pos.mpr hNp)]
      have hcontract (g : G) : ∑ j, ψ j * D.U ⟨lam, i, j⟩ g =
          (Real.sqrt (N : ℝ) : ℂ)⁻¹ * phaseSum (v g) ω := by
        rw [phaseSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hU, ← hscale]
        dsimp only [ψ, v]
        ring
      have hpoint (g : G) : ‖∑ j, ψ j * D.U ⟨lam, i, j⟩ g‖ =
          (Real.sqrt (N : ℝ))⁻¹ * ‖phaseSum (v g) ω‖ := by
        rw [hcontract, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        1 / Real.sqrt 2 * Real.sqrt (N : ℝ) =
            (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) ^ 2 / Real.sqrt 2) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hNp)]
        _ = (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) / Real.sqrt 2) := by rw [Real.sq_sqrt hNp.le]
        _ ≤ (Real.sqrt (N : ℝ))⁻¹ * ∑ g, ‖phaseSum (v g) ω‖ :=
          mul_le_mul_of_nonneg_left hω (by positivity)
        _ = ∑ g, ‖∑ j, ψ j * D.U ⟨lam, i, j⟩ g‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun g _ => (hpoint g).symm)

end Qatlib.Papers.AnyCircuit08.MainResults
