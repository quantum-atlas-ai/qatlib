/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.MomentGram.Hankel
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the symmetrized multiplication operator in an eigenbasis

For a diagonal density matrix the map sending X to (ρX+Xρ)/2 multiplies
each entry by its arithmetic-mean eigenvalue. Its Hilbert–Schmidt moments at
the source i[ρ,H] therefore form a finite weighted moment sequence. Repeated
eigenvalue sums and vanishing commutator entries are handled by the active
spectrum of the moment matrix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.SpectralForms.MomentGram

open Matrix Finset Complex

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Arithmetic-mean eigenvalue on the matrix entry indexed by a pair. -/
noncomputable def pairMean (p : D → ℝ) (t : D × D) : ℝ := (p t.1 + p t.2) / 2

/-- The operator X ↦ (ρX+Xρ)/2 in a basis that diagonalizes ρ. -/
noncomputable def symmMap (p : D → ℝ) (X : Matrix D D ℂ) : Matrix D D ℂ :=
  (2⁻¹ : ℂ) • (diagonal (fun i => (p i : ℂ)) * X + X * diagonal (fun i => (p i : ℂ)))

/-- Commutator source i[ρ,H] for an operator expressed in the density eigenbasis. -/
noncomputable def commSource (p : D → ℝ) (H : Matrix D D ℂ) : Matrix D D ℂ :=
  I • (diagonal (fun i => (p i : ℂ)) * H - H * diagonal (fun i => (p i : ℂ)))

/-- The measured population moment before forming a finite Hankel section. -/
noncomputable def sourceMoment (p : D → ℝ) (H : Matrix D D ℂ) (k : ℕ) : ℝ :=
  ((commSource p H)ᴴ * (symmMap p)^[k] (commSource p H)).trace.re

/-- Weight of one ordered transition in the shifted spectral measure. -/
noncomputable def pairWeight (p : D → ℝ) (H : Matrix D D ℂ) (t : D × D) : ℝ :=
  pairMean p t * normSq (commSource p H t.1 t.2)

private theorem symm_apply (p : D → ℝ) (X : Matrix D D ℂ) (i j : D) :
    symmMap p X i j = (pairMean p (i, j) : ℂ) * X i j := by
  simp [symmMap, pairMean, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  ring

private theorem comm_apply (p : D → ℝ) (H : Matrix D D ℂ) (i j : D) :
    commSource p H i j = I * ((p i : ℂ) - p j) * H i j := by
  simp [commSource, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  ring

private theorem iterate_entry (p : D → ℝ) (X : Matrix D D ℂ) (k : ℕ) (i j : D) :
    (symmMap p)^[k] X i j = (pairMean p (i, j) : ℂ) ^ k * X i j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', symm_apply, ih, pow_succ]; ring

omit [DecidableEq D] in
private theorem trace_entries (X Y : Matrix D D ℂ) :
    (Xᴴ * Y).trace = ∑ t : D × D, star (X t.1 t.2) * Y t.1 t.2 := by
  classical
  rw [Fintype.sum_prod_type]
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply] using
    (Finset.sum_comm (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset D))
      (f := fun j i => star (X i j) * Y i j))

/-- The iterated matrix-and-trace definition agrees with the spectral sum. -/
theorem moment_spectral (p : D → ℝ) (H : Matrix D D ℂ) (k : ℕ) :
    sourceMoment p H k = moment (pairMean p) (fun t => normSq (commSource p H t.1 t.2)) k := by
  classical
  unfold sourceMoment moment
  rw [trace_entries, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨i, j⟩ := t
  rw [iterate_entry]
  change (star (commSource p H i j) * ((pairMean p (i, j):ℂ) ^ k * commSource p H i j)).re = _
  rw [mul_left_comm, ← Complex.ofReal_pow]
  rw [show star (commSource p H i j) * commSource p H i j =
    (normSq (commSource p H i j) : ℂ) from Complex.normSq_eq_conj_mul_self.symm]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_comm _ _

private theorem shifted_moment (p : D → ℝ) (H : Matrix D D ℂ) (k : ℕ) :
    sourceMoment p H (k + 1) = moment (pairMean p) (pairWeight p H) k := by
  rw [moment_spectral]
  unfold moment
  apply Finset.sum_congr rfl
  intro t _
  unfold pairWeight
  rw [pow_succ]
  ring

private theorem weights_nonneg (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (t : D × D) :
    0 ≤ pairWeight p H t :=
  mul_nonneg (div_nonneg (add_nonneg (hp t.1) (hp t.2)) (by norm_num))
    (normSq_nonneg (commSource p H t.1 t.2))

private theorem source_hankel (p : D → ℝ) (H : Matrix D D ℂ) (n : ℕ) :
    Matrix.of (fun i j : Fin n => sourceMoment p H (i.val + j.val + 1)) =
      hankel (pairMean p) (pairWeight p H) n := by
  ext i j
  exact shifted_moment p H (i.val + j.val)

/-- The population Hankel matrix is positive definite exactly up to the
number of distinct supported eigenvalue means, including for singular states. -/
theorem source_pd_iff (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => sourceMoment p H (i.val + j.val + 1))).PosDef ↔
      n ≤ (activeNodes (pairMean p) (pairWeight p H)).card := by
  rw [source_hankel]
  exact hankel_pd_iff (pairMean p) (pairWeight p H) (weights_nonneg p hp H) n

/-- A transition is active precisely when its eigenvalues are unequal and
the corresponding Hamiltonian entry is nonzero. -/
theorem pair_active_iff (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (i j : D) :
    0 < pairWeight p H (i, j) ↔ p i ≠ p j ∧ H i j ≠ 0 := by
  have hmean : 0 ≤ pairMean p (i, j) :=
    div_nonneg (add_nonneg (hp i) (hp j)) (by norm_num)
  rw [pairWeight, mul_pos_iff, or_iff_left (fun hb => (not_lt_of_ge hmean) hb.1), normSq_pos, comm_apply]
  simp only [mul_ne_zero_iff, I_ne_zero, sub_ne_zero, ne_eq, ofReal_inj, not_false_eq_true, true_and]
  constructor
  · exact And.right
  · rintro ⟨hne,hH⟩
    refine ⟨?_, hne, hH⟩
    unfold pairMean
    dsimp
    rcases lt_or_gt_of_ne hne with h | h <;> linarith [hp i, hp j]

/-- Effective transition means count each distinct eigenvalue once, even if it
occurs on several pairs or on both orientations of the same transition. -/
noncomputable def activeMeans (p : D → ℝ) (H : Matrix D D ℂ) : Finset ℝ := by
  classical
  exact (univ.filter (fun t : D × D => p t.1 ≠ p t.2 ∧ H t.1 t.2 ≠ 0)).image (pairMean p)

/-- The distinct effective pair means of the generator are exactly the support
needed for positive definiteness of the population moment matrix. -/
theorem active_means_eq (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) :
    activeNodes (pairMean p) (pairWeight p H) = activeMeans p H := by
  classical
  unfold activeNodes activeMeans
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  exact pair_active_iff p hp H t.1 t.2

/-- A population moment matrix with more columns than distinct transitions
cannot be positive definite. No estimated moment is used. -/
theorem excess_order (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ)
    (hn : (activeMeans p H).card < n) :
    ¬ (Matrix.of (fun i j : Fin n => sourceMoment p H (i.val + j.val + 1))).PosDef := by
  rw [source_pd_iff p hp H, active_means_eq p hp H]
  exact Nat.not_le_of_lt hn

/-- Above the nonzero active spectrum the population moment determinant
vanishes, even when the underlying density operator has full rank. -/
theorem excess_det_zero (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ)
    (hn : (activeMeans p H).card < n) :
    (Matrix.of (fun i j : Fin n => sourceMoment p H (i.val + j.val + 1))).det = 0 := by
  have hpsd : (Matrix.of (fun i j : Fin n => sourceMoment p H (i.val + j.val + 1))).PosSemidef := by
    rw [source_hankel]
    exact hankel_psd (pairMean p) (pairWeight p H) (weights_nonneg p hp H) n
  by_contra h
  exact excess_order p hp H n hn (hpsd.posDef_iff_det_ne_zero.mpr h)

private theorem combo_entry (p : D → ℝ) (H : Matrix D D ℂ) {n : ℕ}
    (v : Fin n → ℝ) (i j : D) :
    (∑ a, v a • (symmMap p)^[a.val] (commSource p H)) i j =
      ((∑ a, (pairMean p (i, j)) ^ a.val * v a : ℝ) : ℂ) * commSource p H i j := by
  rw [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.smul_apply, Complex.real_smul, iterate_entry, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

private theorem combo_zero_iff (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ)
    {n : ℕ} (v : Fin n → ℝ) :
    (∑ a, v a • (symmMap p)^[a.val] (commSource p H)) = 0 ↔
      ∀ z ∈ activeNodes (pairMean p) (pairWeight p H), (∑ a, z ^ a.val * v a) = 0 := by
  classical
  constructor
  · intro h z hz
    rw [active_means_eq p hp H] at hz
    obtain ⟨⟨i, j⟩, ht, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hd,hH⟩ := (Finset.mem_filter.mp ht).2
    have hc : commSource p H i j ≠ 0 := by
      rw [comm_apply]
      exact mul_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hd))) hH
    have he := congrArg (fun X : Matrix D D ℂ => X i j) h
    change (∑ a, v a • (symmMap p)^[a.val] (commSource p H)) i j = 0 at he
    rw [combo_entry] at he
    exact_mod_cast (mul_eq_zero.mp he).resolve_right hc
  · intro h
    ext i j
    rw [combo_entry]
    by_cases hc : commSource p H i j = 0
    · simp [hc]
    · have htr : p i ≠ p j ∧ H i j ≠ 0 := by
        contrapose! hc
        rw [comm_apply]
        by_cases he : p i = p j
        · simp [he]
        · simp [hc he]
      have hz : pairMean p (i, j) ∈ activeNodes (pairMean p) (pairWeight p H) := by
        rw [active_means_eq p hp H]
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, rfl⟩
      rw [h _ hz]
      simp

/-- The actual iterates of i[ρ,H] are independent precisely through the
number of distinct active pair means in the spectrum of the density matrix. -/
theorem orbit_indep_iff (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ) :
    LinearIndependent ℝ (fun a : Fin n => (symmMap p)^[a.val] (commSource p H)) ↔
      n ≤ (activeMeans p H).card := by
  rw [← active_means_eq p hp H, ← hankel_pd_iff _ _ (weights_nonneg p hp H)]
  rw [Fintype.linearIndependent_iff]
  have hpsd := hankel_psd (pairMean p) (pairWeight p H) (weights_nonneg p hp H) n
  constructor
  · intro hind
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 ?_
    intro v hv
    have hle := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at *
    apply lt_of_le_of_ne hle
    intro heq
    have hz := (hankel_null_iff _ _ (weights_nonneg p hp H) v).mp heq.symm
    exact hv (funext (hind v ((combo_zero_iff p hp H v).mpr hz)))
  · intro hpd v hzero i
    have hz := (hankel_null_iff _ _ (weights_nonneg p hp H) v).mpr
      ((combo_zero_iff p hp H v).mp hzero)
    by_cases hv : v = 0
    · simp [hv]
    · have hp' := hpd.dotProduct_mulVec_pos hv
      simp [hz] at hp'

/-- The number of independent Krylov iterates is bounded by
the number of distinct undivided pair sums from unequal eigenvalues. -/
theorem order_le_sums (p : D → ℝ) (hp : ∀ i, 0 ≤ p i) (H : Matrix D D ℂ) (n : ℕ)
    (h : LinearIndependent ℝ (fun a : Fin n => (symmMap p)^[a.val] (commSource p H))) :
    n ≤ ((Finset.univ.filter (fun t : D × D => p t.1 ≠ p t.2)).image
      (fun t => p t.1 + p t.2)).card := by
  classical
  apply ((orbit_indep_iff p hp H n).1 h).trans
  apply Finset.card_le_card_of_injOn (fun z => 2 * z)
  · intro z hz
    obtain ⟨⟨i, j⟩,ht,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩, ?_⟩
    dsimp [pairMean]
    ring
  · intro a _ b _ hab
    change 2 * a = 2 * b at hab
    linarith

end Qatlib.Foundations.SpectralForms.MomentGram
