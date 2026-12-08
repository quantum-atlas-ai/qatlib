/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagation
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.EarlyClockGap

@[expose] public section

/-!
# The physical history subspace and its reduced clock Hamiltonian

The physical path of [AharonovEtAl2007Adiabatic], Eq. (4), preserves the
span of the circuit history vectors. In the orthonormal history basis its
restriction is precisely the interpolating clock Hamiltonian from Eqs. (7)
and (8). Each propagation block contributes the outer product of an adjacent
clock difference to that compression.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Distinct unary times have orthogonal history vectors and each history vector has unit norm. -/
theorem history_embedding_isometry {n L : ℕ} (gates : GateSeq n) :
    (historyEmbedding (L := L) gates)ᴴ * historyEmbedding (L := L) gates =
      (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) := by
  ext t u
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases htu : t = u
  · subst u
    rw [ite_eq_left rfl]
    have hsum (x : CompBasis n) :
        (∑ c : ClockBasis L, (historyEmbedding (L := L) gates)ᴴ t (x,c) *
          historyEmbedding (L := L) gates (x,c) t) = ((Complex.normSq (alpha gates t x) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single (legalClock L t)]
      · simp only [Matrix.conjTranspose_apply, historyEmbedding, gamma, ite_true,
          Complex.star_def, Complex.normSq_eq_conj_mul_self]
      · intro c _ hc
        simp [Matrix.conjTranspose_apply, historyEmbedding, gamma, hc]
      · simp
    simp_rw [hsum, ← Complex.ofReal_sum]
    change ((normSq (alpha gates t) : ℝ) : ℂ) = 1
    rw [show normSq (alpha gates t) = 1 from prefix_state_normalized gates t]
    norm_num
  · rw [ite_eq_right htu]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro c _
    have hclock : legalClock L t ≠ legalClock L u := fun h => htu (legal_clock_injective L h)
    by_cases hc : c = legalClock L t
    · have hd : c ≠ legalClock L u := fun h => hclock (hc.symm.trans h)
      simp [Matrix.conjTranspose_apply, historyEmbedding, gamma, hd]
    · simp [Matrix.conjTranspose_apply, historyEmbedding, gamma, hc]

/-- In the history sequence, the next computational vector is obtained by the actual next gate. -/
private theorem history_alpha_step {n L : ℕ} (gates : GateSeq n) (l : Fin L) :
    gateMatrix (gates l) *ᵥ alpha gates l = alpha gates (l.val + 1) := by
  unfold alpha
  rw [prefix_succ, mulVec_mulVec]

/-- The adjoint of the actual next gate takes the next computational vector back one step. -/
private theorem history_alpha_unstep {n L : ℕ} (gates : GateSeq n) (l : Fin L) :
    (gateMatrix (gates l))ᴴ *ᵥ alpha gates (l.val + 1) = alpha gates l := by
  have h := (Matrix.mem_unitaryGroup_iff').mp (gate_matrix_unitary (gates l))
  rw [Matrix.star_eq_conjTranspose] at h
  rw [← history_alpha_step gates l, mulVec_mulVec, h, Matrix.one_mulVec]

/-- The two consecutive clock indices of an edge are distinct. -/
private theorem castSucc_ne_succ {L : ℕ} (l : Fin L) : l.castSucc ≠ l.succ := by
  intro h
  have hl := congrArg Fin.val h
  simp at hl

/-- The actual physical gate block acts on an adjacent history pair and vanishes at all
other history times. -/
private theorem source_prop_on_history {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (l : Fin L) (t : Fin (L + 1)) :
    (sourceProp hL (gateMatrix (gates l)) l).mat *ᵥ gamma gates t =
      if t = l.castSucc then gamma gates l.castSucc - gamma gates l.succ
      else if t = l.succ then gamma gates l.succ - gamma gates l.castSucc
      else 0 := by
  change (sourceProp hL (gateMatrix (gates l)) l).mat *ᵥ
    clockTagged (legalClock L t) (alpha gates t) = _
  rw [source_prop_on_legal_clock]
  by_cases hp : t = l.castSucc
  · rw [ite_eq_left hp, ite_eq_left hp, hp]
    exact congrArg (fun v => gamma gates l.castSucc - clockTagged (legalClock L l.succ) v)
      (history_alpha_step gates l)
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hq : t = l.succ
    · rw [ite_eq_left hq, ite_eq_left hq, hq]
      exact congrArg (fun v => gamma gates l.succ - clockTagged (legalClock L l.castSucc) v)
        (history_alpha_unstep gates l)
    · rw [ite_eq_right hq, ite_eq_right hq]

/-- The positive rank-one contribution of the adjacent clock difference at the given step. -/
private def clockEdgeGram {L : ℕ} (l : Fin L) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  fun j t => star (clockDiff L l j) * clockDiff L l t

/-- An edge block intertwines the physical history basis with the matching reduced rank-one
matrix. -/
private theorem source_prop_intertwines {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (l : Fin L) : (sourceProp hL (gateMatrix (gates l)) l).mat * historyEmbedding (L := L) gates =
      historyEmbedding (L := L) gates * clockEdgeGram l := by
  ext x t
  have ha := congrFun (source_prop_on_history hL gates l t) x
  change ((sourceProp hL (gateMatrix (gates l)) l).mat * historyEmbedding (L := L) gates) x t = _ at ha
  rw [ha, Matrix.mul_apply]
  change _ = ∑ j, gamma gates j x * (star (clockDiff L l j) * clockDiff L l t)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hsum : (∑ j, gamma gates j x * star (clockDiff L l j)) =
      gamma gates l.castSucc x - gamma gates l.succ x := by
    simp [clockDiff, star_sub, apply_ite star, mul_sub, Finset.sum_sub_distrib, mul_ite]
  rw [hsum]
  have hne := castSucc_ne_succ l
  by_cases hp : t = l.castSucc
  · simp [hp, clockDiff, hne.symm]
  · by_cases hq : t = l.succ
    · subst t
      rw [ite_eq_right hne.symm, ite_eq_left rfl]
      simp only [Pi.sub_apply, clockDiff, ite_eq_right hne, ite_true, zero_sub, mul_neg, mul_one]
      ring
    · have hpa : l.castSucc ≠ t := Ne.symm hp
      have hqa : l.succ ≠ t := Ne.symm hq
      simp [hp, hq, clockDiff, hpa, hqa]

/-- Summing the elementary clock-edge Gram matrices gives the actual reduced path Gram matrix. -/
private theorem sum_clock_edge_gram (L : ℕ) :
    (∑ l : Fin L, clockEdgeGram l) = (clockDiff L)ᴴ * clockDiff L := by
  ext i j
  simp [clockEdgeGram, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The final physical Hamiltonian intertwines the history basis with Eq. (8). -/
theorem final_history_intertwines {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    (sourceFinal n L hL gates).mat * historyEmbedding (L := L) gates =
      historyEmbedding (L := L) gates * S0Final L := by
  have hin : Hinput n L hL * historyEmbedding (L := L) gates =
      (0 : Matrix (TotalBasis n L) (Fin (L + 1)) ℂ) := by
    ext x t
    exact congrFun (input_penalty_on_history hL gates t) x
  have hc : Hclock n L hL * historyEmbedding (L := L) gates =
      (0 : Matrix (TotalBasis n L) (Fin (L + 1)) ℂ) := by
    ext x t
    exact congrFun (clock_penalty_on_history hL gates t) x
  change (((1 / 2 : ℂ) • (∑ l : Fin L, (sourceProp hL (gateMatrix (gates l)) l).mat)) +
    Hinput n L hL + Hclock n L hL) * historyEmbedding (L := L) gates = _
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, hin, hc, add_zero, add_zero, Matrix.sum_mul]
  simp_rw [source_prop_intertwines hL gates]
  rw [← Matrix.mul_sum, sum_clock_edge_gram, final_eq_gram L (by omega), Matrix.mul_smul]

/-- The corrected physical path in Eq. (4) intertwines with the prescribed reduced clock path
on the whole history span, as needed for Claim 3.4 and Lemma 3.5. -/
theorem source_path_history_intertwines {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    (sourcePath n L hL gates s).mat * historyEmbedding (L := L) gates =
      historyEmbedding (L := L) gates * (HS0 L s).mat := by
  change (((↑(1 - s) : ℂ) • (Hinit n L hL).mat) +
      ((s : ℂ) • (sourceFinal n L hL gates).mat)) * historyEmbedding (L := L) gates =
    historyEmbedding (L := L) gates * (((↑(1 - s) : ℂ) • S0Init L) + (s : ℂ) • S0Final L)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul]
  exact congrArg₂ (fun A B : Matrix (TotalBasis n L) (Fin (L + 1)) ℂ =>
    (↑(1 - s) : ℂ) • A + (s : ℂ) • B)
      (initial_history_intertwines hL gates) (final_history_intertwines hL gates)

/-- Claim 3.4. Every history-span vector stays in the history span under the corrected path,
with the coordinate action of `HS0`. -/
theorem source_path_preserves_history {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ)
    (v : Vector (Fin (L + 1))) :
    (sourcePath n L hL gates s).mat *ᵥ (historyEmbedding (L := L) gates *ᵥ v) =
      historyEmbedding (L := L) gates *ᵥ ((HS0 L s).mat *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, source_path_history_intertwines hL gates s]

/-- Compressing the corrected physical Hamiltonian into the orthonormal history basis yields
exactly the reduced clock Hamiltonian of Lemma 3.5. -/
theorem source_path_history_compression {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    (restrict (historyEmbedding (L := L) gates) (sourcePath n L hL gates s)
      (history_embedding_isometry gates)).mat = (HS0 L s).mat := by
  change ((historyEmbedding (L := L) gates)ᴴ * (sourcePath n L hL gates s).mat) *
    historyEmbedding (L := L) gates = _
  rw [Matrix.mul_assoc, source_path_history_intertwines hL gates s, ← Matrix.mul_assoc,
    history_embedding_isometry gates, Matrix.one_mul]

end Qatlib.Papers.AdiabEquiv04.MainResults
