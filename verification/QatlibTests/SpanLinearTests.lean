/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpanProgReich09.MainResults.LinearChange
public import Qatlib.Papers.SpanProgReich09.MainResults.BipartiteEigen
public import Qatlib.Papers.SpanProgReich09.MainResults.SwapCompression
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

noncomputable section
open scoped BigOperators Classical
open Matrix
open Qatlib.Papers.SpanProgReich09.MainResults
open Qatlib.Papers.SpanProgReich09.MainResults.Section8
open Qatlib.Foundations.PureStateMath.SwapCompress
open Qatlib.Papers.SpanProgReich09.MainResults

namespace QatlibTests.SpanLinearTests

/-- The one-bit identity has one available input vector exactly when the bit is true. -/
def bitSpan : SpanProgram 1 where
  dim := 1
  idx := 1
  target := fun _ => 1
  vec := fun _ _ => 1
  label := fun _ => some (0, true)

/-- A genuinely complex change of basis exercises inverse-adjoint transport. -/
def complexScale : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 2 + Complex.I

/-- The selected complex basis matrix is invertible. -/
theorem scaleNonzero : complexScale.det ≠ 0 := by
  simp only [Matrix.det_fin_one, complexScale]
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

/-- The source model accepts the nonempty true-input example. -/
theorem acceptsTrue : bitSpan.fP (fun _ => true) = true := by
  unfold SpanProgram.fP
  apply ite_eq_left
  refine ⟨fun _ => 1, ?_⟩
  ext i
  simp [bitSpan, SpanProgram.combo, SpanProgram.piCoeff, SpanProgram.Available,
    SpanProgram.IsFree]

/-- The source model rejects the nonempty false-input example. -/
theorem rejectsFalse : bitSpan.fP (fun _ => false) = false := by
  unfold SpanProgram.fP
  apply ite_eq_right
  rintro ⟨w, hw⟩
  have h := congrFun hw (0 : Fin 1)
  have hn (i : Fin bitSpan.idx) : ¬bitSpan.Available (fun _ => false) i := by
    simp [SpanProgram.Available, SpanProgram.IsFree, bitSpan]
  have hz : bitSpan.combo (fun _ => false) w = 0 := by
    ext i
    simp only [SpanProgram.combo, SpanProgram.piCoeff, hn, ite_false, zero_mul,
      Finset.sum_const_zero, Pi.zero_apply]
  rw [hz] at h
  change (0 : ℂ) = 1 at h
  exact zero_ne_one h

/-- Complex basis transport preserves true acceptance on the actual model. -/
theorem scaledAccepts : (bitSpan.applyLin complexScale).fP (fun _ => true) = true := by
  rw [functionEq bitSpan complexScale scaleNonzero, acceptsTrue]

/-- Complex basis transport preserves false rejection on the actual model. -/
theorem scaledRejects : (bitSpan.applyLin complexScale).fP (fun _ => false) = false := by
  rw [functionEq bitSpan complexScale scaleNonzero, rejectsFalse]

/-- The original all-real-cost statement includes a concrete negative cost vector. -/
theorem negativeCosts (x : BitString 1) :
    (bitSpan.applyLin complexScale).witnessSize (fun _ => -3) x =
      bitSpan.witnessSize (fun _ => -3) x := by
  exact witnessSizeEq bitSpan complexScale scaleNonzero _ x

/-- A nonzero rectangular example has singular value two. -/
def rectB : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 2

/-- The scalar two block has a nonzero positive bipartite eigenvector. -/
theorem rectPositive : IsEigenvector (bipAdj rectB) 2
    (Sum.elim (fun _ => 1) (fun _ => 1)) := by
  constructor
  · intro h
    have hh := congrFun h (Sum.inl 0)
    norm_num at hh
  · rw [bipAction]
    ext i
    cases i <;> simp [rectB, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- Both squared eigenvectors retain nonzero components in the forward direction. -/
theorem rectForward :
    IsEigenvector (rectB * rectBᴴ) 4 (fun _ => 1) ∧
      IsEigenvector (rectBᴴ * rectB) 4 (fun _ => 1) := by
  have h := (prop88Forward rectB 2 (by norm_num) _ _ rectPositive).2
  norm_num at h ⊢
  exact h

/-- The converse realizes both signs at a positive squared eigenvalue. -/
theorem rectConverse : IsEigenvector (bipAdj rectB) (-2)
    (Sum.elim (fun _ => 1) (fun _ => -1)) := by
  have h := (prop88Converse rectB 4 (by norm_num) _ rectForward.1).2.2
  norm_num [rectB, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at h
  exact h

/-- A nonnormalized complex source amplitude table checks actual conjugation. -/
def amplitudes : Fin 2 → Fin 2 → ℂ :=
  ![![Complex.I, 2 + Complex.I], ![3, 4]]

/-- The compressed swap gives the correct nonreal off-diagonal entry. -/
theorem complexEntry : szegedyM amplitudes 0 1 = 6 - 3 * Complex.I := by
  rw [swapEntry]
  simp [amplitudes]
  ring

/-- Empty vertex sets are handled without inventing an eigenvector. -/
theorem emptySwap (φ : Fin 0 → Fin 0 → ℂ) : szegedyM φ = 0 := by
  ext i
  exact Fin.elim0 i

/- The complete original forward header remains valid on the source predicates.
The old redundant DecidableEq arguments are deliberately retained in this anonymous
interface check; the named source implementation needs only Fintype. -/
example {T U : Type} [Fintype T] [DecidableEq T]
    [Fintype U] [DecidableEq U] (B : Matrix T U ℂ) (ρ : ℝ) (hρ : ρ ≠ 0)
    (ψT : T → ℂ) (ψU : U → ℂ)
    (heig : IsEigenvector (bipAdj B) ρ (Sum.elim ψT ψU)) :
    IsEigenvector (bipAdj B) (-ρ) (Sum.elim ψT (fun u => -ψU u)) ∧
      IsEigenvector (B * Bᴴ) (ρ ^ 2) ψT ∧
        IsEigenvector (Bᴴ * B) (ρ ^ 2) ψU := by
  exact prop88Forward B ρ hρ ψT ψU heig

/- The complete original converse header is checked without a new assumption. -/
example {T U : Type} [Fintype T] [DecidableEq T]
    [Fintype U] [DecidableEq U] (B : Matrix T U ℂ) (lam : ℝ) (hlam : 0 < lam)
    (φ : T → ℂ) (heig : IsEigenvector (B * Bᴴ) lam φ) :
    IsEigenvector (Bᴴ * B) lam (Bᴴ *ᵥ φ) ∧
      IsEigenvector (bipAdj B) (Real.sqrt lam)
        (Sum.elim φ (fun u => (1 / Real.sqrt lam) * (Bᴴ *ᵥ φ) u)) ∧
      IsEigenvector (bipAdj B) (-(Real.sqrt lam))
        (Sum.elim φ (fun u => -(1 / Real.sqrt lam) * (Bᴴ *ᵥ φ) u)) := by
  exact prop88Converse B lam hlam φ heig

/-- A nonzero eigenvalue cannot be hidden in an empty left vertex set. -/
theorem noEmptyEigen (B : Matrix (Fin 0) (Fin 1) ℂ)
    (u : Fin 0 → ℂ) (v : Fin 1 → ℂ)
    (h : IsEigenvector (bipAdj B) 2 (Sum.elim u v)) : False := by
  have hn := (Qatlib.Foundations.PureStateMath.BipEigen.bipNonzero
    B 2 (by norm_num) u v h).1
  exact hn (Subsingleton.elim _ _)

end QatlibTests.SpanLinearTests
