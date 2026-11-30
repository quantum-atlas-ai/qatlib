/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiagPowerBQP06.MainResults.Hardness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.CStarAlgebra.Basic

@[expose] public section

/-!
# Clock matrix from a finite real gate sequence

The clock of [JanzingWocjan2006a], Section 4, takes each gate acting on the work
register and moves its output one clock position forward. The symmetric matrix
uses the forward and backward edges with weights one half, scaling the
symmetric matrix of the first preprint by its norm bound of two. This file verifies
the forward transport, the normalized operator norm and row support bounds,
and the unconditional scalar cosine bound used for the moment gap.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiagPowerBQP06.MainResults

variable {I : Type*} {M : ℕ}

/-- The cyclic shift of Section 4, with the gate at the input clock position and the work matrix
written in output-row, input-column convention. -/
def forwardClock (U : ZMod M → Matrix I I ℝ) : Matrix (ZMod M × I) (ZMod M × I) ℝ :=
  fun i j => if i.1 = j.1 + 1 then U j.1 i.2 j.2 else 0

/-- The real symmetric matrix whose diagonal powers define the estimation instance. -/
noncomputable def symmetricClock (U : ZMod M → Matrix I I ℝ) :
    Matrix (ZMod M × I) (ZMod M × I) ℝ :=
  (1 / 2 : ℝ) • (forwardClock U + (forwardClock U).transpose)

/-- The clock Hamiltonian is symmetric for every gate table. -/
theorem symmetric_clock_isSymm (U : ZMod M → Matrix I I ℝ) :
    (symmetricClock U).IsSymm := by
  show (symmetricClock U).transpose = symmetricClock U
  rw [symmetricClock, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- The forward and backward candidate columns of a row, obtained from
the corresponding work row and column of the two adjacent gates. -/
def clockRowCandidates [DecidableEq I] (row col : ZMod M → I → Finset I)
    (i : ZMod M × I) : Finset (ZMod M × I) :=
  (row (i.1 - 1) i.2).map ⟨fun j => (i.1 - 1, j), fun _ _ h => congrArg Prod.snd h⟩ ∪
    (col i.1 i.2).map ⟨fun j => (i.1 + 1, j), fun _ _ h => congrArg Prod.snd h⟩

/-- Every nonzero clock entry is supplied by a row of the preceding gate or a
column of the current gate. The resulting candidate list has at most `r+c` entries. -/
theorem symmetric_clock_row_bound [DecidableEq I] (U : ZMod M → Matrix I I ℝ)
    (row col : ZMod M → I → Finset I) (r c : ℕ)
    (hr : ∀ t i j, U t i j ≠ 0 → j ∈ row t i)
    (hc : ∀ t i j, U t j i ≠ 0 → j ∈ col t i)
    (hrsize : ∀ t i, (row t i).card ≤ r) (hcsize : ∀ t i, (col t i).card ≤ c)
    (i : ZMod M × I) :
    (∀ j, symmetricClock U i j ≠ 0 → j ∈ clockRowCandidates row col i) ∧
      (clockRowCandidates row col i).card ≤ r + c := by
  constructor
  · intro j hj
    have h : forwardClock U i j ≠ 0 ∨ forwardClock U j i ≠ 0 := by
      by_contra! h
      exact hj (by simp [symmetricClock, h.1, h.2])
    rcases h with h | h
    · have ht : i.1 = j.1 + 1 := by
        by_contra hn
        exact h (by simp [forwardClock, hn])
      have hwork : U j.1 i.2 j.2 ≠ 0 := by simpa [forwardClock, ht] using h
      have hj' : j.1 = i.1 - 1 := eq_sub_of_add_eq ht.symm
      apply Finset.mem_union_left
      refine Finset.mem_map.mpr ⟨j.2, ?_, Prod.ext hj'.symm rfl⟩
      exact hj' ▸ hr _ _ _ hwork
    · have ht : j.1 = i.1 + 1 := by
        by_contra hn
        exact h (by simp [forwardClock, hn])
      have hwork : U i.1 j.2 i.2 ≠ 0 := by simpa [forwardClock, ht] using h
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨j.2, hc _ _ _ hwork, Prod.ext ht.symm rfl⟩
  · unfold clockRowCandidates
    exact (Finset.card_union_le _ _).trans
      (by simpa only [Finset.card_map] using Nat.add_le_add (hrsize (i.1 - 1) i.2) (hcsize i.1 i.2))

section Transport

variable [NeZero M] [Fintype I]

/-- Real orthogonal work gates give an orthogonal forward clock. Distinct
output clock labels use disjoint input clock labels. -/
theorem forward_clock_mul_transpose [DecidableEq I] (U : ZMod M → Matrix I I ℝ)
    (hU : ∀ t, U t * (U t).transpose = 1) :
    forwardClock U * (forwardClock U).transpose = 1 := by
  ext ⟨t, x⟩ ⟨s, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply]
  by_cases hs : t = s
  · subst s
    rw [Finset.sum_eq_single (t - 1)]
    · have hpred : t = (t - 1) + 1 := (sub_add_cancel _ _).symm
      have hentry := congrArg (fun A : Matrix I I ℝ => A x y) (hU (t - 1))
      change (∑ j, U (t - 1) x j * U (t - 1) y j) = (1 : Matrix I I ℝ) x y at hentry
      rw [Matrix.one_apply] at hentry ⊢
      simp only [forwardClock, ite_eq_left hpred, Prod.mk.injEq, true_and]
      exact hentry
    · intro k _ hk
      have hn : t ≠ k + 1 := fun he => hk (eq_sub_of_add_eq he.symm)
      simp [forwardClock, hn]
    · simp
  · rw [Matrix.one_apply, ite_eq_right (fun h => hs (congrArg Prod.fst h))]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : t = k + 1
    · have hsk : s ≠ k + 1 := fun he => hs (hk.trans he.symm)
      simp [forwardClock, hsk]
    · simp [forwardClock, hk]

/-- Averaging the forward orthogonal matrix and its transpose gives a
symmetric contraction in the Euclidean operator norm. -/
theorem symmetric_clock_norm_le_one [DecidableEq I] [Nonempty I]
    (U : ZMod M → Matrix I I ℝ) (hU : ∀ t, U t * (U t).transpose = 1) :
    ‖symmetricClock U‖ ≤ 1 := by
  have hu : forwardClock U ∈ Matrix.unitaryGroup (ZMod M × I) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact forward_clock_mul_transpose U hU
  have hw : ‖forwardClock U‖ = 1 := CStarRing.norm_of_mem_unitary hu
  have ht : ‖(forwardClock U).transpose‖ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, hw]
  rw [symmetricClock, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖forwardClock U‖ + ‖(forwardClock U).transpose‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = 1 := by rw [hw, ht]; norm_num

/-- A wavefunction supported at one clock time with a supplied work state. -/
def atClock (t : ZMod M) (ψ : I → ℝ) : ZMod M × I → ℝ :=
  fun i => if i.1 = t then ψ i.2 else 0

/-- One forward step increments the clock and applies exactly the gate at the old time. -/
theorem forward_clock_step (U : ZMod M → Matrix I I ℝ) (t : ZMod M) (ψ : I → ℝ) :
    (forwardClock U).mulVec (atClock t ψ) = atClock (t + 1) ((U t).mulVec ψ) := by
  funext ⟨s, i⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, atClock, forwardClock, mul_ite]

/-- Execute the chronological work gates starting at clock zero for `k` steps. -/
def clockWork (U : ZMod M → Matrix I I ℝ) (ψ : I → ℝ) : ℕ → I → ℝ
  | 0 => ψ
  | k + 1 => (U (k : ZMod M)).mulVec (clockWork U ψ k)

/-- The `k`th power of the constructed clock applies the `k` specified work gates
and places the result at clock `k mod M`. -/
theorem forward_clock_pow [DecidableEq I] (U : ZMod M → Matrix I I ℝ) (ψ : I → ℝ) (k : ℕ) :
    ((forwardClock U) ^ k).mulVec (atClock 0 ψ) = atClock (k : ZMod M) (clockWork U ψ k) := by
  induction k with
  | zero => simp [clockWork]
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, forward_clock_step]
      simp [clockWork, Nat.cast_succ]

/-- After a full clock cycle, the basis clock register has returned to zero
and the work register contains the chronological product of that cycle's gates. -/
theorem forward_clock_lap [DecidableEq I] (U : ZMod M → Matrix I I ℝ) (ψ : I → ℝ) :
    ((forwardClock U) ^ M).mulVec (atClock 0 ψ) = atClock 0 (clockWork U ψ M) := by
  simpa using forward_clock_pow U ψ M

end Transport

open Qatlib.Papers.DiagPowerBQP06.MainResults.Hardness

/-- All even-angle cosine samples in the folded spectrum of an odd clock are
at least `-cos(π/M)`. -/
theorem clock_cosine_lower (M : ℕ) (hM : 3 ≤ M) (l : Fin (halfIdx M)) :
    -(Real.cos (Real.pi / (M : ℝ))) ≤ lam0 M l := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hidx : 2 * (l : ℕ) + 1 ≤ M := by
    have hl := l.isLt
    unfold halfIdx at hl
    omega
  have hidxR : 2 * (l : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hidx
  have hx : 2 * Real.pi * (l : ℝ) / (M : ℝ) ≤ Real.pi - Real.pi / (M : ℝ) := by
    rw [sub_div' hMpos.ne', div_le_div_iff_of_pos_right hMpos]
    nlinarith [mul_le_mul_of_nonneg_left hidxR Real.pi_pos.le]
  rw [lam0, ← Real.cos_pi_sub]
  apply Real.antitoneOn_cos (Set.mem_Icc.mpr ⟨by positivity, ?_⟩)
    (Set.mem_Icc.mpr ⟨?_, sub_le_self _ (by positivity)⟩) hx
  · linarith [show 0 ≤ Real.pi / (M : ℝ) by positivity]
  · exact le_trans (by positivity : 0 ≤ 2 * Real.pi * (l : ℝ) / (M : ℝ)) hx

/-- The cubic folded cosine moment lies within a quarter of its endpoint
weight `1/M`. Both tails are bounded using the nonzero angles and their weights. -/
theorem folded_clock_moment_bounds (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) :
    3 / (4 * (M : ℝ)) < E0moment M (M ^ 3) ∧
      E0moment M (M ^ 3) < 5 / (4 * (M : ℝ)) := by
  classical
  let l₀ : Fin (halfIdx M) := ⟨0, by simp [halfIdx]⟩
  have hMpos : (0 : ℝ) < M := by positivity
  have hm₀ : mass0 M l₀ = 1 / (M : ℝ) := by simp [l₀, mass0]
  have hP (l : Fin (halfIdx M)) : 0 ≤ mass0 M l := by
    unfold mass0
    split <;> positivity
  have htail : ∑ l ∈ Finset.univ.erase l₀, mass0 M l ≤ 1 := by
    have hsum : ∑ l ∈ Finset.univ.erase l₀, mass0 M l =
        ((halfIdx M - 1 : ℕ) : ℝ) * (2 / (M : ℝ)) := by
      trans ∑ _l ∈ Finset.univ.erase l₀, (2 / (M : ℝ))
      · apply Finset.sum_congr rfl
        intro l hl
        have hn : (l : ℕ) ≠ 0 := fun he => (Finset.mem_erase.mp hl).1 (Fin.ext he)
        simp [mass0, hn]
      · simp [Finset.card_erase_of_mem (Finset.mem_univ l₀), nsmul_eq_mul]
    have hle : 2 * (halfIdx M - 1) ≤ M := by unfold halfIdx; omega
    have hleR : (2 : ℝ) * ((halfIdx M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    rw [hsum, ← mul_div_assoc, div_le_one hMpos]
    linarith
  have hdecay := cos_pow_decay_strict M hM
  have hlo := E0moment_lower_of_min M (M ^ 3) l₀ _ rfl hodd.pow
    (clock_cosine_lower M hM) (neg_neg_of_pos (cos_pi_div_pos M hM)) hm₀ htail hP
  have hstrict := E0_exceeds_three_quarters_inv M (M ^ 3) (by omega) hodd.pow _ hlo hdecay
  refine ⟨hstrict, ?_⟩
  let b := Real.cos (Real.pi / (M : ℝ))
  have hb : 0 ≤ b := (cos_pi_div_pos M hM).le
  have hupper (l : Fin (halfIdx M)) (hl : l ∈ Finset.univ.erase l₀) : lam0 M l ≤ b := by
    have hne : (l : ℕ) ≠ 0 := fun he => (Finset.mem_erase.mp hl).1 (Fin.ext he)
    have hlo : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne)
    have hval : 2 * (l : ℕ) ≤ M := by
      have hh := l.isLt
      unfold halfIdx at hh
      omega
    have hvalR : 2 * (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hval
    have horder : Real.pi / (M : ℝ) ≤ 2 * Real.pi * (l : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hMpos]
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
    have hπ : 2 * Real.pi * (l : ℝ) / (M : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hMpos]
      nlinarith only [mul_le_mul_of_nonneg_left hvalR Real.pi_pos.le]
    exact Real.antitoneOn_cos ⟨by positivity, horder.trans hπ⟩ ⟨by positivity, hπ⟩ horder
  have htail_upper : (∑ l ∈ Finset.univ.erase l₀, mass0 M l * lam0 M l ^ (M ^ 3))
      ≤ b ^ (M ^ 3) := by
    calc
      _ ≤ ∑ l ∈ Finset.univ.erase l₀, mass0 M l * b ^ (M ^ 3) :=
        Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
          (hodd.pow.strictMono_pow.monotone (hupper l hl)) (hP l)
      _ = (∑ l ∈ Finset.univ.erase l₀, mass0 M l) * b ^ (M ^ 3) := by
        rw [Finset.sum_mul]
      _ ≤ 1 * b ^ (M ^ 3) := mul_le_mul_of_nonneg_right htail (pow_nonneg hb _)
      _ = _ := one_mul _
  have hE : E0moment M (M ^ 3) =
      (∑ l ∈ Finset.univ.erase l₀, mass0 M l * lam0 M l ^ (M ^ 3)) + 1 / (M : ℝ) := by
    unfold E0moment
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ l₀), hm₀]
    simp [lam0, l₀]
  rw [hE]
  have hscale : 1 / (M : ℝ) + 1 / (4 * (M : ℝ)) = 5 / (4 * (M : ℝ)) := by ring
  change b ^ (M ^ 3) < _ at hdecay
  linarith only [htail_upper, hdecay, hscale]

/-- The folded cosine spectrum gives the strict inverse-clock-size gap
with the original scalar weight and spectral conditions derived from `M`.
The verifier margin can be at least one third in either direction. -/
theorem folded_clock_moment_gap (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) (α₀ α₁ : ℝ) :
    let gap := α₀ * E0moment M (M ^ 3) + α₁ * E1moment M (M ^ 3)
    (1 / 3 ≤ α₀ - α₁ → 1 / (4 * (M : ℝ)) < gap) ∧
    (α₀ - α₁ ≤ -(1 / 3) → gap < -(1 / (4 * (M : ℝ)))) := by
  have hstrict := (folded_clock_moment_bounds M hM hodd).1
  have hpos : 0 ≤ E0moment M (M ^ 3) :=
    (show 0 ≤ 3 / (4 * (M : ℝ)) by positivity).trans hstrict.le
  have hscale : (1 / 3 : ℝ) * (3 / (4 * (M : ℝ))) = 1 / (4 * (M : ℝ)) := by
    ring
  have hgap := mul_lt_mul_of_pos_left hstrict (by norm_num : (0 : ℝ) < 1 / 3)
  rw [hscale] at hgap
  dsimp only
  rw [moment_sign_split M (M ^ 3) hodd hodd.pow]
  constructor
  · intro hh
    exact hgap.trans_le (mul_le_mul_of_nonneg_right hh hpos)
  · intro hh
    have hneg := mul_le_mul_of_nonneg_right hh hpos
    rw [neg_mul] at hneg
    exact hneg.trans_lt (neg_lt_neg hgap)

/-- In the first preprint the accept bit is copied, so the positive- and
negative-sector weights are `1-p/2` and `p/2`. The centered normalized
moment separates the acceptance promises around the threshold `E₀/2`. -/
theorem copy_clock_moment_gap (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) (p : ℝ) :
    let E₀ := E0moment M (M ^ 3)
    let entry := (1 - p / 2) * E₀ + (p / 2) * E1moment M (M ^ 3)
    (p ≤ 1 / 3 → E₀ / 2 + 1 / (8 * (M : ℝ)) < entry) ∧
    (2 / 3 ≤ p → entry < E₀ / 2 - 1 / (8 * (M : ℝ))) := by
  have h := folded_clock_moment_gap M hM hodd (1 - p) p
  have hneg := E1moment_eq_neg M (M ^ 3) hodd hodd.pow
  dsimp only at h ⊢
  rw [hneg] at h ⊢
  constructor
  · intro hp
    have hhigh := h.1 (by linarith)
    nlinarith only [hhigh, show (1 : ℝ) / (4 * (M : ℝ)) = 2 * (1 / (8 * (M : ℝ))) by ring]
  · intro hp
    have hlow := h.2 (by linarith)
    nlinarith only [hlow, show (1 : ℝ) / (4 * (M : ℝ)) = 2 * (1 / (8 * (M : ℝ))) by ring]

/-- For the copy-of-answer weights of the first preprint, a threshold given
by the clock size alone is `11/(24M)` with margin `1/(24M)`. This bound
uses the lower and upper cosine tails of the same folded moment. -/
theorem copy_clock_rational_gap (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) (p : ℝ) :
    let entry := (1 - p / 2) * E0moment M (M ^ 3) + p / 2 * E1moment M (M ^ 3)
    (p ≤ 1 / 3 → 11 / (24 * (M : ℝ)) + 1 / (24 * (M : ℝ)) < entry) ∧
    (2 / 3 ≤ p → entry < 11 / (24 * (M : ℝ)) - 1 / (24 * (M : ℝ))) := by
  have bounds := folded_clock_moment_bounds M hM hodd
  have hpos : 0 ≤ E0moment M (M ^ 3) :=
    (show 0 ≤ 3 / (4 * (M : ℝ)) by positivity).trans bounds.1.le
  dsimp only
  rw [E1moment_eq_neg M (M ^ 3) hodd hodd.pow]
  constructor
  · intro hp
    have hlow := mul_lt_mul_of_pos_left bounds.1 (by norm_num : (0 : ℝ) < 2 / 3)
    have hcoef := mul_le_mul_of_nonneg_right (show (2 / 3 : ℝ) ≤ 1 - p by linarith) hpos
    have hscale : (2 / 3 : ℝ) * (3 / (4 * (M : ℝ))) =
        11 / (24 * (M : ℝ)) + 1 / (24 * (M : ℝ)) := by ring
    nlinarith only [hcoef, hlow, hscale]
  · intro hp
    have hhigh := mul_lt_mul_of_pos_left bounds.2 (by norm_num : (0 : ℝ) < 1 / 3)
    have hcoef := mul_le_mul_of_nonneg_right (show 1 - p ≤ (1 / 3 : ℝ) by linarith) hpos
    have hscale : (1 / 3 : ℝ) * (5 / (4 * (M : ℝ))) =
        11 / (24 * (M : ℝ)) - 1 / (24 * (M : ℝ)) := by ring
    nlinarith only [hcoef, hhigh, hscale]

end Qatlib.Papers.DiagPowerBQP06.MainResults
