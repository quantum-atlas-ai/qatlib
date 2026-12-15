/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm

@[expose] public section

/-!
# Full-space norm accounting for the five-local clock Hamiltonian

The input and clock penalties in [AharonovEtAl2007Adiabatic], §3.1.1, are
coordinate projections. A forward propagation term from Eqs. (5) and (6)
factors as a clock-pattern projection, a computational gate tensored with
a clock-bit permutation, and a second clock-pattern projection. Its adjoint
has the same norm. This gives an operator norm at most `n + 3L` for the
interpolation when the propagation gates are contractions, as needed in
the runtime accounting in §3.1.3.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_apply)
open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_tensorGate)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A coordinate projection is diagonal with the indicator of its selected coordinates. -/
private theorem coordinate_proj_eq_diag {I : Type} [DecidableEq I]
    (P : I → Prop) [DecidablePred P] :
    basisProj P = diagonal (fun i => if P i then (1 : ℂ) else 0) := by
  ext i j
  by_cases h : i = j <;> simp [basisProj, h]

/-- Coordinate selection is a contraction for the Euclidean operator norm. -/
private theorem coordinate_proj_norm {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] : ‖basisProj P‖ ≤ 1 := by
  rw [coordinate_proj_eq_diag, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  split_ifs <;> norm_num

/-- A sum of `m` matrices with norm at most `b` has norm at most `mb`. -/
private theorem matrix_sum_bound {I K : Type} [Fintype I] [DecidableEq I]
    [Fintype K] (A : K → Matrix I I ℂ) (b : ℝ) (h : ∀ k, ‖A k‖ ≤ b) :
    ‖∑ k, A k‖ ≤ (Fintype.card K : ℝ) * b := by
  calc
    _ ≤ ∑ k, ‖A k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : K, b := Finset.sum_le_sum fun k _ => h k
    _ = _ := by simp [nsmul_eq_mul]

/-- The `L-1` adjacent clock penalty terms have norm at most `L-1` in total. -/
theorem clock_penalty_norm_le (n L : ℕ) (hL : 2 ≤ L) :
    ‖Hclock n L hL‖ ≤ ((L - 1 : ℕ) : ℝ) := by
  unfold Hclock
  calc
    _ ≤ ∑ _ : Fin (L - 1), (1 : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => coordinate_proj_norm _)
    _ = _ := by simp [nsmul_eq_mul]

/-- The `n` input penalty terms have norm at most `n` in total. -/
theorem input_penalty_norm_le (n L : ℕ) (hL : 2 ≤ L) : ‖Hinput n L hL‖ ≤ n := by
  unfold Hinput
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => coordinate_proj_norm _)
    _ = _ := by simp [nsmul_eq_mul]

/-- The full initial Hamiltonian in Eq. (4) has norm at most `n + L`. -/
theorem initial_clock_hamiltonian_norm_le (n L : ℕ) (hL : 2 ≤ L) :
    ‖(Hinit n L hL).mat‖ ≤ (n : ℝ) + L := by
  have hi := input_penalty_norm_le n L hL
  have hc := clock_penalty_norm_le n L hL
  have ht : ‖Hclockinit n L hL‖ ≤ 1 := coordinate_proj_norm _
  have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  change ‖Hclockinit n L hL + Hinput n L hL + Hclock n L hL‖ ≤ _
  have ha := norm_add_le (Hclockinit n L hL + Hinput n L hL) (Hclock n L hL)
  have hb := norm_add_le (Hclockinit n L hL) (Hinput n L hL)
  linarith

/-- Flip the indicated clock bit and leave every other bit unchanged. -/
def flipClock {L : ℕ} (l : Fin L) : Equiv.Perm (ClockBasis L) :=
  Function.Involutive.toPerm (fun c k => if k = l then (c k).rev else c k) (by
    intro c
    funext k
    by_cases h : k = l <;> simp [h])

/-- The masked clock-bit permutation with a specified computational gate. -/
def maskedClockFlip {n L : ℕ} (l : Fin L) (P Q : ClockBasis L → Prop)
    [DecidablePred P] [DecidablePred Q] (U : Matrix (CompBasis n) (CompBasis n) ℂ) :
    Matrix (TotalBasis n L) (TotalBasis n L) ℂ :=
  basisProj (liftClock n L P) * TensorGate U ((flipClock l).permMatrix ℂ) *
    basisProj (liftClock n L Q)

/-- Left and right coordinate projections restrict the two endpoints of a matrix entry. -/
private theorem restrict_proj_apply {I : Type} [Fintype I] [DecidableEq I]
    (P Q : I → Prop) [DecidablePred P] [DecidablePred Q] (A : Matrix I I ℂ) (x y : I) :
    (basisProj P * A * basisProj Q) x y = if P x ∧ Q y then A x y else 0 := by
  rw [coordinate_proj_eq_diag P, coordinate_proj_eq_diag Q, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : P x <;> by_cases hq : Q y <;> simp [hp, hq]

/-- A masked clock transition fixes every spectator bit, and its entry is exactly the
computational gate entry on the two selected clock patterns. -/
theorem masked_clock_flip_entry {n L : ℕ} (l : Fin L) (P Q : ClockBasis L → Prop)
    [DecidablePred P] [DecidablePred Q] (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (hP : ∀ c, P c → c l = 1) (hQ : ∀ c, Q c → c l = 0)
    (x y : TotalBasis n L) :
    maskedClockFlip l P Q U x y =
      if (∀ k : Fin L, k ≠ l → x.2 k = y.2 k) ∧ (P x.2 ∧ Q y.2) then U x.1 y.1 else 0 := by
  classical
  rw [maskedClockFlip, restrict_proj_apply]
  change (if P x.2 ∧ Q y.2 then TensorGate U ((flipClock l).permMatrix ℂ) x y else 0) = _
  by_cases h : P x.2 ∧ Q y.2
  · have he : (flipClock l) x.2 = y.2 ↔ ∀ k : Fin L, k ≠ l → x.2 k = y.2 k := by
      constructor
      · intro heq k hk
        have hh := congrFun heq k
        change (if k = l then (x.2 k).rev else x.2 k) = y.2 k at hh
        simpa only [ite_eq_right hk] using hh
      · intro hm
        funext k
        change (if k = l then (x.2 k).rev else x.2 k) = y.2 k
        by_cases hk : k = l
        · subst k
          rw [ite_eq_left rfl, hP x.2 h.1, hQ y.2 h.2]
          decide
        · rw [ite_eq_right hk, hm k hk]
    have hperm : (flipClock l).permMatrix ℂ x.2 y.2 =
        if (flipClock l) x.2 = y.2 then (1 : ℂ) else 0 := by
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [ite_eq_left h, tensorGate_apply, hperm]
    by_cases hg : ∀ k : Fin L, k ≠ l → x.2 k = y.2 k
    · rw [ite_eq_left (he.mpr hg), mul_one, ite_eq_left ⟨hg, h⟩]
    · rw [ite_eq_right (fun hw => hg (he.mp hw)), mul_zero, ite_eq_right (fun hw => hg hw.1)]
  · exact (ite_eq_right h).trans (ite_eq_right (fun hw => h hw.2)).symm

/-- A clock propagation off-diagonal combined with a contractive gate is contractive. -/
theorem masked_clock_flip_norm_le {n L : ℕ} (l : Fin L) (P Q : ClockBasis L → Prop)
    [DecidablePred P] [DecidablePred Q] (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (hU : ‖U‖ ≤ 1) : ‖maskedClockFlip l P Q U‖ ≤ 1 := by
  let A := basisProj (liftClock n L P)
  let B := basisProj (liftClock n L Q)
  let C := TensorGate U ((flipClock l).permMatrix ℂ)
  have ha : ‖A‖ ≤ 1 := coordinate_proj_norm _
  have hb : ‖B‖ ≤ 1 := coordinate_proj_norm _
  have hc : ‖C‖ ≤ 1 := by
    change ‖TensorGate U ((flipClock l).permMatrix ℂ)‖ ≤ 1
    rw [l2_norm_tensorGate]
    exact (mul_le_mul hU (Matrix.permMatrix_l2_opNorm_le (flipClock l)) (norm_nonneg _) zero_le_one).trans_eq (by simp)
  have hab : ‖A * C‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul A C).trans ((mul_le_mul ha hc (norm_nonneg _) zero_le_one).trans_eq (by simp))
  change ‖A * C * B‖ ≤ 1
  exact (Matrix.l2_opNorm_mul (A * C) B).trans
    ((mul_le_mul hab hb (norm_nonneg _) zero_le_one).trans_eq (by simp))

/-- The full propagation block has norm at most four, accounting for its two diagonal
projections and its forward and backward transitions. -/
theorem clock_propagation_term_norm_le {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (hU : ‖U‖ ≤ 1) :
    let F := maskedClockFlip l (nextPattern n L hL l) (prevPattern n L hL l) U
    ‖basisProj (liftClock n L (prevPattern n L hL l)) +
      basisProj (liftClock n L (nextPattern n L hL l)) - F - Fᴴ‖ ≤ 4 := by
  dsimp only
  let P := basisProj (liftClock n L (prevPattern n L hL l))
  let Q := basisProj (liftClock n L (nextPattern n L hL l))
  let F := maskedClockFlip l (nextPattern n L hL l) (prevPattern n L hL l) U
  change ‖P + Q - F - Fᴴ‖ ≤ 4
  have hp : ‖P‖ ≤ 1 := coordinate_proj_norm _
  have hq : ‖Q‖ ≤ 1 := coordinate_proj_norm _
  have hf : ‖F‖ ≤ 1 := masked_clock_flip_norm_le _ _ _ _ hU
  have ha := norm_add_le P Q
  have hb := norm_sub_le (P + Q) F
  have hc := norm_sub_le (P + Q - F) Fᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at hc
  linarith

/-- The full interpolation has norm at most `n + 3L` when its propagation blocks have norm
at most four. The bound uses the `1/2` weight in Eq. (4) and the actual locked penalties. -/
theorem full_clock_path_norm_from_terms (n L : ℕ) (hL : 2 ≤ L)
    (B : Fin L → Matrix (TotalBasis n L) (TotalBasis n L) ℂ)
    (hB : ∀ l, ‖B l‖ ≤ 4) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖((↑(1 - s) : ℂ) • (Hinit n L hL).mat) + (s : ℂ) •
      ((1 / 2 : ℂ) • (∑ l, B l) + Hinput n L hL + Hclock n L hL)‖ ≤ (n : ℝ) + 3 * L := by
  let A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ :=
    (1 / 2 : ℂ) • (∑ l, B l) + Hinput n L hL + Hclock n L hL
  have hsum : ‖∑ l, B l‖ ≤ (L : ℝ) * 4 := by
    simpa only [Fintype.card_fin] using matrix_sum_bound B 4 hB
  have hpen := input_penalty_norm_le n L hL
  have hclk := clock_penalty_norm_le n L hL
  have hclk' : ‖Hclock n L hL‖ ≤ (L : ℝ) :=
    hclk.trans (by exact_mod_cast Nat.sub_le L 1)
  have hhalf : ‖((1 / 2 : ℂ) • (∑ l, B l))‖ ≤ (2 : ℝ) * L := by
    rw [norm_smul]
    norm_num
    linarith
  have hA : ‖A‖ ≤ (n : ℝ) + 3 * L := by
    have ha := norm_add_le ((1 / 2 : ℂ) • (∑ l, B l)) (Hinput n L hL)
    have hb := norm_add_le ((1 / 2 : ℂ) • (∑ l, B l) + Hinput n L hL) (Hclock n L hL)
    change ‖(1 / 2 : ℂ) • (∑ l, B l) + Hinput n L hL + Hclock n L hL‖ ≤ _
    linarith
  have hi : ‖(Hinit n L hL).mat‖ ≤ (n : ℝ) + 3 * L := by
    have hh := initial_clock_hamiltonian_norm_le n L hL
    linarith [Nat.cast_nonneg (α := ℝ) L]
  change ‖((↑(1 - s) : ℂ) • (Hinit n L hL).mat) + (s : ℂ) • A‖ ≤ _
  calc
    _ ≤ (1 - s) * ‖(Hinit n L hL).mat‖ + s * ‖A‖ := by
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
        abs_of_nonneg (sub_nonneg.mpr hs')] using
          norm_add_le ((↑(1 - s) : ℂ) • (Hinit n L hL).mat) ((s : ℂ) • A)
    _ ≤ (1 - s) * ((n : ℝ) + 3 * L) + s * ((n : ℝ) + 3 * L) :=
      add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hs')) (mul_le_mul_of_nonneg_left hA hs)
    _ = _ := by ring

/-- When every computational wire appears in the first `L` two-qubit gates, the number of
computational wires is at most `2L`, as used in the final runtime bound of Claim 3.9. -/
theorem active_wire_count_le {n L : ℕ} (gates : GateSeq n)
    (hused : ∀ q : Fin n, ∃ l : Fin L, (gates l).i = q ∨ (gates l).j = q) : n ≤ 2 * L := by
  let wire : Fin L × Fin 2 → Fin n := fun k => if k.2 = 0 then (gates k.1).i else (gates k.1).j
  have hsurj : Function.Surjective wire := by
    intro q
    obtain ⟨l, h | h⟩ := hused q
    · exact ⟨(l, 0), by simpa [wire] using h⟩
    · exact ⟨(l, 1), by simpa [wire] using h⟩
  simpa [Fintype.card_prod, mul_comm] using Fintype.card_le_of_surjective wire hsurj

end Qatlib.Papers.AdiabEquiv04.MainResults
