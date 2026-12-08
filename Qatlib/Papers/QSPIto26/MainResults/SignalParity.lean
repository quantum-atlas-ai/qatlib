/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QSPIto26.MainResults.SignalBudget
public import Qatlib.Papers.QSPIto26.MainResults.Lemma6.MQSPParity
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# Nonvanishing and parity of genuine M-QSP words

[ItoEtAl2026], Lemmas 5–6. At the common input a_j=1, simultaneous inversion
fixes evaluation. The odd off-diagonal entry therefore evaluates to zero, and
the determinant identity forces a nonzero diagonal polynomial. Substituting
−a_j counts the parity of the physical signals acting on that coordinate.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QSPIto26.MainResults

open Qatlib.Papers.QSPIto26.MainResults
open Core Lemma6
open scoped Matrix BigOperators

private def atOne (m : ℕ) : MLaurent m →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (ExpVec m) 1

private theorem at_one_inv {m : ℕ} (Q : MLaurent m) : atOne m (substInv m Q) = atOne m Q := by
  have he : (atOne m).toRingHom.comp (substInv m) = (atOne m).toRingHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      change atOne m (substInv m (C' c)) = atOne m (C' c)
      rw [Lemma3.substInv_C']
    · intro k
      change atOne m (substInv m (mono k)) = atOne m (mono k)
      rw [Lemma3.substInv_mono]
      simp [atOne,mono,AddMonoidAlgebra.lift_single]
  exact DFunLike.congr_fun he Q

/-- Every constructing word has P nonzero. Evaluation at all ones avoids any
leading-degree hypothesis for arbitrary Laurent polynomials. -/
theorem constructing_diagonal_nonzero {m n : ℕ} (P Q : MLaurent m) (h : Constructible n P Q) :
    P ≠ 0 := by
  have hq := congrArg (atOne m) (Lemma3.lemma3_inversion P Q h).2
  rw [at_one_inv,map_neg] at hq
  have hzero : atOne m Q = 0 := by linear_combination (1/2 : ℂ) * hq
  have hd := congrArg (atOne m) (Lemma4.det_identity P Q h)
  intro hp
  simp [hp,hzero] at hd

private theorem signed_coeff {m : ℕ} (j : Fin m) (P : MLaurent m) (k : ExpVec m) :
    (substNeg j P).coeff k = P.coeff k * (-1 : ℂ)^(k j) := by
  have hl : substNeg j P = P.coeff.sum (fun a b => b • negAtHom j (Multiplicative.ofAdd a)) :=
    AddMonoidAlgebra.lift_apply _ _
  rw [hl]
  simp only [negAtHom_ofAdd, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
  rw [Finsupp.sum_eq_single k]
  · simp [negAtMon_apply]
  · intro a _ ha
    simp [negAtMon_apply,Ne.symm ha]
  · simp

/-- Per-variable and total degrees of P have the parities of the variable's
occurrences and the total signal count, respectively, for every actual word. -/
theorem actual_signal_parity {m n : ℕ} (φ : Fin (n+1) → ℝ) (s : Fin n → Fin m)
    (P Q : MLaurent m) (hw : wordMatrix n φ s = !![P,Q;-starOp Q,starOp P]) :
    (∀ j : Fin m, degVar j P % 2 = (Finset.univ.filter (fun k : Fin n => s k = j)).card % 2) ∧
      degTotal P % 2 = n % 2 := by
  classical
  have hne : P.coeff.support.Nonempty := by
    by_contra h
    apply constructing_diagonal_nonzero P Q ⟨φ,s,hw⟩
    exact AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp
      (Finset.not_nonempty_iff_eq_empty.mp h))
  have hdeg (j : Fin m) :
      degVar j P % 2 = (Finset.univ.filter (fun k : Fin n => s k = j)).card % 2 := by
    let c := (Finset.univ.filter (fun k : Fin n => s k = j)).card
    have h := substNeg_wordMatrix j φ s
    rw [hw] at h
    have he : substNeg j P = (-1 : ℂ)^(c : ℤ) • P :=
      congrFun (congrFun h 0) 0
    obtain ⟨k,hk,hmax⟩ := Finset.exists_mem_eq_sup P.coeff.support hne (fun k => Int.natAbs (k j))
    have hcoeff := congrArg (fun X : MLaurent m => X.coeff k) he
    rw [signed_coeff] at hcoeff
    have hsign : (-1 : ℂ) ^ (k j) = (-1 : ℂ) ^ (c : ℤ) := by
      apply mul_left_cancel₀ (Finsupp.mem_support_iff.mp hk)
      simpa [mul_comm] using hcoeff
    have hmod := neg_one_zpow_inj hsign
    change degVar j P % 2 = c % 2
    rw [show degVar j P = Int.natAbs (k j) from hmax]
    omega
  refine ⟨hdeg,?_⟩
  have hcard (j : Fin m) :
      (Finset.univ.filter (fun k : Fin n => s k = j)).card =
        ∑ k : Fin n, if s k = j then 1 else 0 := by simp
  have hsum : ∑ j : Fin m, (Finset.univ.filter (fun k : Fin n => s k = j)).card = n := by
    simp_rw [hcard]
    rw [Finset.sum_comm]
    simp
  change (∑ j : Fin m, degVar j P) % 2 = _
  rw [←hsum]
  exact Nat.ModEq.sum (fun j _ => hdeg j)

/-- Once Algorithm 1 accepts a pair at some budget, its attainable budgets over
all actual signal words are exactly the total degree plus an even surplus. -/
theorem attainable_lengths_of_acceptance {m n : ℕ} (hm : 0 < m) (P Q : MLaurent m)
    (h : mqspCDA P Q n = true) (k : ℕ) :
    Constructible k P Q ↔ ∃ t, k = degTotal P + 2*t := by
  constructor
  · intro hc
    have lo := degree_le_signal_budget P Q hc
    obtain ⟨φ,s,hw⟩ := hc
    have hp := (actual_signal_parity φ s P Q hw).2
    exact ⟨(k-degTotal P)/2,by omega⟩
  · exact fun hk => PolynomialTime.mqspCDA_constructive P Q hm
      ((accepted_lengths_iff P Q h k).2 hk)

end Qatlib.Papers.QSPIto26.MainResults
