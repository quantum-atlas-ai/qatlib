/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamInversion26.SpinInversion.SpectralSumset.SpectralRoute
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Compile the spectral sumset witness into a clean inversion word

[LaiJingHuangWang2026], Theorem 1 and Theorem S2
([arXiv v2](https://arxiv.org/html/2607.29382v2)).
Each routed query uses a fixed permutation controlled by the data label.
The query register is returned to its initial label and the accumulated
phase equals a common phase times the inverse spectral phase.
-/

namespace Qatlib.Papers.HamInversion26.SpinInversion

open scoped BigOperators Kronecker Matrix
open Qatlib.Papers.HamInversion26.SpinInversion.Model
open Qatlib.Papers.HamInversion26.SpinInversion.SpectralSumset

variable {K : ℕ}

/-- Every fixed gate of an indexed forward-query word is unitary. -/
def FixedGatesUnitary {X : Type*} [Fintype X] [DecidableEq X] :
    {q : ℕ} → Word X q → Prop
  | _, .done g => g ∈ Matrix.unitaryGroup X ℂ
  | _, .step g tail => g ∈ Matrix.unitaryGroup X ℂ ∧ FixedGatesUnitary tail

/-- Multiplying the last gate by another unitary preserves the fixed-gate condition. -/
private theorem prepend_unitary {X : Type*} [Fintype X] [DecidableEq X]
    {g : Matrix X X ℂ} (hg : g ∈ Matrix.unitaryGroup X ℂ)
    {q : ℕ} (w : Word X q) (hw : FixedGatesUnitary w) :
    FixedGatesUnitary (Word.prependGate g w) := by
  cases w with
  | done g₀ => exact mul_mem hg hw
  | step g₀ tail => exact ⟨mul_mem hg hw.1, hw.2⟩

/-- The seam of two unitary words consists of a product of unitary gates. -/
private theorem seq_unitary {X : Type*} [Fintype X] [DecidableEq X] {q p : ℕ}
    {w : Word X q} {v : Word X p} (hw : FixedGatesUnitary w) (hv : FixedGatesUnitary v) :
    FixedGatesUnitary (Word.seq w v) := by
  induction v with
  | done g => exact prepend_unitary hv w hw
  | step g tail ih => exact ⟨hv.1, ih hv.2⟩

/-- The fixed permutation swaps the initial and requested query labels in each data branch. -/
private def controlledSwap (initial : Fin K) (route : Fin K → Fin K) :
    Equiv.Perm (Fin K × Fin K) where
  toFun x := (x.1, Equiv.swap initial (route x.1) x.2)
  invFun x := (x.1, Equiv.swap initial (route x.1) x.2)
  left_inv := fun ⟨i, j⟩ =>
    congrArg (Prod.mk i) ((Equiv.swap initial (route i)).symm_apply_apply j)
  right_inv := fun ⟨i, j⟩ =>
    congrArg (Prod.mk i) ((Equiv.swap initial (route i)).apply_symm_apply j)

/-- A permutation matrix is unitary. -/
private theorem permutation_unitary {X : Type*} [Fintype X] [DecidableEq X]
    (p : Equiv.Perm X) : p.permMatrix ℂ ∈ Matrix.unitaryGroup X ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- Route into the requested eigenspace and undo the routing after one oracle call. -/
private noncomputable def routedStep (initial : Fin K) (route : Fin K → Fin K) :
    Word (Fin K × Fin K) 1 :=
  let p := controlledSwap initial route
  .step (p.permMatrix ℂ) (.done ((p⁻¹).permMatrix ℂ))

/-- A routed query conjugates the diagonal oracle by a fixed permutation. -/
private theorem eval_routed_step (initial : Fin K) (route : Fin K → Fin K)
    (scalar : Fin K → ℂ) :
    (routedStep initial route).eval (Matrix.diagonal fun ij => scalar ij.2) =
      Matrix.diagonal (fun ij => scalar ((controlledSwap initial route) ij).2) := by
  let p := controlledSwap initial route
  simp only [routedStep, Word.eval_step, Word.eval_done]
  change p.toPEquiv.toMatrix * Matrix.diagonal (fun ij => scalar ij.2) * p.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  exact Matrix.submatrix_diagonal_equiv (fun ij => scalar ij.2) p

/-- Compile the schedule into exactly one forward query per slot. -/
private noncomputable def routedWord (initial : Fin K) :
    (q : ℕ) → (Fin q → Fin K → Fin K) → Word (Fin K × Fin K) q
  | 0, _ => .done 1
  | q + 1, route => Word.seq (routedWord initial q (fun s => route s.castSucc))
      (routedStep initial (route (Fin.last q)))

/-- All gates used to compile the schedule are products of fixed permutation matrices. -/
private theorem routed_word_unitary (initial : Fin K) (q : ℕ) (route : Fin q → Fin K → Fin K) :
    FixedGatesUnitary (routedWord initial q route) := by
  induction q with
  | zero => exact one_mem _
  | succ q ih =>
    rw [routedWord]
    have hstep : FixedGatesUnitary (routedStep initial (route (Fin.last q))) := by
      simp only [routedStep, FixedGatesUnitary]
      exact ⟨permutation_unitary _, permutation_unitary _⟩
    exact seq_unitary (ih (fun s => route s.castSucc)) hstep

/-- The routed word is diagonal on both registers and multiplies the selected phases. -/
private theorem eval_routed_word (initial : Fin K) (q : ℕ) (route : Fin q → Fin K → Fin K)
    (scalar : Fin K → ℂ) :
    (routedWord initial q route).eval (Matrix.diagonal fun ij => scalar ij.2) =
      Matrix.diagonal (fun ij => ∏ s, scalar ((controlledSwap initial (route s)) ij).2) := by
  induction q with
  | zero => simp [routedWord]
  | succ q ih =>
    rw [routedWord, Word.eval_seq, eval_routed_step, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    funext ij
    rw [Fin.prod_univ_castSucc, mul_comm]

/-- A sumset witness lists one allowed spectral label per query slot. -/
private theorem exists_schedule (lam : Fin K → ℝ) {q : ℕ} {v : ℝ}
    (h : SumOf q (Finset.univ.image lam) v) :
    ∃ r : Fin q → Fin K, (∑ s, lam (r s)) = v := by
  classical
  obtain ⟨m, hm, hmem, hv⟩ := h
  have hl : m.toList.length = q := by simpa using hm
  clear hm
  subst q
  have hlabel (s : Fin m.toList.length) : ∃ j, lam j = m.toList.get s := by
    have h := hmem (m.toList.get s) (Multiset.mem_toList.mp (List.get_mem m.toList s))
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact ⟨j, hj⟩
  choose r hr using hlabel
  refine ⟨r, ?_⟩
  simp_rw [hr]
  rw [← List.sum_ofFn, List.ofFn_get]
  simpa using hv

/-- Every feasible sumset witness yields a word at its exact query count, with unitary fixed
gates, unit-modulus common phase, and the query register restored on all input columns. -/
theorem spectral_sumset_routing (initial : Fin K) (lam : Fin K → ℝ) {q : ℕ}
    (h : KappaWitness (Finset.univ.image lam) q) :
    ∃ (c : ℝ) (w : Word (Fin K × Fin K) q), FixedGatesUnitary w ∧
      (∀ t : ℝ, ‖Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖ = 1) ∧
      ∀ (t : ℝ) (out : Fin K × Fin K) (input : Fin K),
        w.eval ((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ spectralUnitary lam t) out (input, initial) =
          if out.2 = initial then
            Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) * (spectralUnitary lam t)ᴴ out.1 input
          else 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  choose selected hselected using fun i : Fin K =>
    exists_schedule lam (hc (lam i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let route : Fin q → Fin K → Fin K := fun s i => selected i s
  refine ⟨c, routedWord initial q route, routed_word_unitary _ _ _,
    fun t => Complex.norm_exp_I_mul_ofReal (c * t), ?_⟩
  intro t out input
  rw [spectralUnitary, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_conjTranspose]
  simp only [one_mul]
  have hword := eval_routed_word initial q route
    (fun j => Complex.exp (Complex.I * ((lam j * t : ℝ) : ℂ)))
  rw [congrArg (fun M : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ =>
    M out (input, initial)) hword]
  by_cases he : out = (input, initial)
  · subst out
    rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, Matrix.diagonal_apply_eq, Pi.star_apply]
    have hroute (s : Fin q) : ((controlledSwap initial (route s)) (input, initial)).2 =
        selected input s := by
      change (Equiv.swap initial (selected input s)) initial = selected input s
      exact Equiv.swap_apply_left _ _
    simp_rw [hroute]
    rw [← Complex.exp_sum, star_exp_I_mul, ← Complex.exp_add, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← Finset.sum_mul, hselected]
    congr 1
    push_cast
    ring
  · rw [Matrix.diagonal_apply_ne _ he]
    by_cases hq : out.2 = initial
    · have hd : out.1 ≠ input := fun hd => he (Prod.ext hd hq)
      simp [hq, Matrix.diagonal_apply_ne _ hd]
    · simp [hq]

end Qatlib.Papers.HamInversion26.SpinInversion
