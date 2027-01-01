/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.DifferentiatedHierarchy
public import Qatlib.Papers.SwitchAdiab12.MainResults.SwitchingEnds

@[expose] public section

/-!
# Instantaneous dependence of the expansion coefficients

As indicated on page 7 of [ElgartHagedorn2012SwitchAdiab], each finite
coefficient is determined by the derivatives of the Hamiltonian at one
time and the selected energy there. The proof compares the two equations
of (II.2) at the two times.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A D : Branch E) {s t : ℝ}

private theorem diagonal_eq (hp : A.P s = D.P t) (n k : ℕ) (hne : 0 < n + k)
    (ih : ∀ i l, 2 * i + l < 2 * n + k → i + l ≤ n + k →
      iteratedDeriv l (A.B i) s = iteratedDeriv l (D.B i) t) :
    let X := iteratedDeriv k (A.B n) s
    let Y := iteratedDeriv k (D.B n) t
    X - A.P s * X - X * A.P s = Y - D.P t * Y - Y * D.P t := by
  let X := iteratedDeriv k (A.B n) s
  let Y := iteratedDeriv k (D.B n) t
  let U := A.P s * X - D.P t * Y
  let V := X * A.P s - Y * D.P t
  have hd : X - Y = (∑ i ∈ range (n + 1), ∑ l ∈ range (k + 1),
      ((if i = 0 then if l = 0 then U else 0 else 0) +
       (if i = n then if l = k then V else 0 else 0))) := by
    unfold X Y
    rw [A.differentiated_projection, D.differentiated_projection, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have ht := mem_range.mp hi
    have hu := mem_range.mp hl
    by_cases h : i = 0 ∧ l = 0
    · rcases h with ⟨rfl, rfl⟩
      rcases (show n ≠ 0 ∨ k ≠ 0 by omega) with hn | hk
      · simp [Ne.symm hn, U, X, Y]
      · simp [Ne.symm hk, U, X, Y]
    by_cases h' : i = n ∧ l = k
    · rcases h' with ⟨rfl, rfl⟩
      rcases (show i ≠ 0 ∨ l ≠ 0 by omega) with hn | hk
      · simp [hn, V, X, Y]
      · simp [hk, V, X, Y]
    rw [ih i l (by omega) (by omega), ih (n - i) (k - l) (by omega) (by omega), sub_self]
    split_ifs <;> first | omega | simp
  simp only [sum_add_distrib] at hd
  simp [sum_ite_irrel] at hd
  change X - A.P s * X - X * A.P s = Y - D.P t * Y - Y * D.P t
  unfold U V at hd
  rw [hp] at hd ⊢
  apply sub_eq_zero.mp
  calc
    _ = (X - Y) - ((D.P t * X - D.P t * Y) + (X * D.P t - Y * D.P t)) := by abel
    _ = 0 := sub_eq_zero.mpr hd

private theorem commutator_eq (n k : ℕ)
    (hh : ∀ j ≤ n + k, iteratedDeriv j A.H s = iteratedDeriv j D.H t)
    (ih : ∀ i l, 2 * i + l < 2 * n + k → i + l ≤ n + k →
      iteratedDeriv l (A.B i) s = iteratedDeriv l (D.B i) t) :
    let X := iteratedDeriv k (A.B n) s
    let Y := iteratedDeriv k (D.B n) t
    A.H s * X - X * A.H s = D.H t * Y - Y * D.H t := by
  have he : iteratedDeriv k (fun r => A.H r * A.B n r - A.B n r * A.H r) s =
      iteratedDeriv k (fun r => D.H r * D.B n r - D.B n r * D.H r) t := by
    cases n with
    | zero => rw [funext A.commutator_zero, funext D.commutator_zero]; simp
    | succ n =>
      rw [funext (A.commutator n), funext (D.commutator n),
        iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_const_smul_field,
        ← iteratedDeriv_succ', ← iteratedDeriv_succ', ih n (k + 1) (by omega) (by omega)]
  rw [A.differentiated_commutator, D.differentiated_commutator] at he
  refine add_left_cancel (he.trans (congrArg (· + _) ?_))
  refine sum_congr rfl fun j hj => ?_
  have ht := mem_range.mp hj
  rw [hh (j + 1) (by omega), ih n (k - (j + 1)) (by omega) (by omega)]

/-- The kth derivative of coefficient n only depends on the Hamiltonian
derivatives of orders zero through n+k and the selected energy at this point.
The paths may have different histories and different gap lower bounds. -/
theorem coefficient_local (n k : ℕ) (he : A.energy s = D.energy t)
    (hh : ∀ j ≤ n + k, iteratedDeriv j A.H s = iteratedDeriv j D.H t) :
    iteratedDeriv k (A.B n) s = iteratedDeriv k (D.B n) t := by
  have hH : A.H s = D.H t := by simpa using hh 0 (Nat.zero_le _)
  have hp : A.P s = D.P t := by rw [P, P, hH, he]
  suffices h : ∀ d i l : ℕ, 2 * i + l = d → i + l ≤ n + k →
      iteratedDeriv l (A.B i) s = iteratedDeriv l (D.B i) t from h _ n k rfl le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i l hd hi
    by_cases hn : 0 < i + l
    · have hu (j m : ℕ) (hj : 2 * j + m < 2 * i + l) (hm : j + m ≤ i + l) :
          iteratedDeriv m (A.B j) s = iteratedDeriv m (D.B j) t :=
        ih _ (hj.trans_eq hd) j m rfl (hm.trans hi)
      have hc := A.commutator_eq D i l (fun j hj => hh j (hj.trans hi)) hu
      have hf := A.diagonal_eq D hp i l hn hu
      let X := iteratedDeriv l (A.B i) s
      let Y := iteratedDeriv l (D.B i) t
      have hr : correction (A.P s) (A.R s) (X - A.P s * X - X * A.P s)
          (A.H s * X - X * A.H s) = X := (A.isolated s).recover_operator X
      have hR : A.R s = D.R t := by rw [R, R, hH, he]
      dsimp only at hc hf
      unfold X at hr
      rw [hf, hc, hp, hR] at hr
      exact hr.symm.trans ((D.isolated t).recover_operator Y)
    rw [show i = 0 by omega, show l = 0 by omega, iteratedDeriv_zero, iteratedDeriv_zero,
      B_zero, B_zero, hp]

/-- If the first n+k derivatives of H vanish at a time, so does the kth
derivative of coefficient n whenever n+k is positive. No locally constant
neighborhood or endpoint assumption is needed. -/
theorem flat_at (n k : ℕ) (hne : 0 < n + k)
    (hh : ∀ j : ℕ, 1 ≤ j → j ≤ n + k → iteratedDeriv j A.H s = 0) :
    iteratedDeriv k (A.B n) s = 0 := by
  let C : Branch E := ⟨fun _ => A.H s, fun _ => A.energy s, A.gap,
    contDiff_const, continuous_const, fun _ => A.isolated s⟩
  have hs : Function.support (deriv C.H) ⊆ Set.Icc (0 : ℝ) 1 := by simp [C]
  refine (A.coefficient_local C (t := 0) n k rfl ?_).trans (C.flat hs n k hne 0 (Or.inl le_rfl))
  intro j hj
  by_cases hz : j = 0
  · subst j
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
  change _ = iteratedDeriv j (fun _ : ℝ => A.H s) 0
  rw [hh j (by omega) hj, iteratedDeriv_const, ite_eq_right hz]

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
