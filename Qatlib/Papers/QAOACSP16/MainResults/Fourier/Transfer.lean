/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Characters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Typicality and nonconstant coefficients

The equivalence (2.2)–(2.3) uses the full predicate distribution.
In particular it imposes no independence between the coefficients
of distinct monomials of a single predicate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Walsh

open PredicateFour.CSPModel PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A constant has zero projection at any nonempty support. -/
theorem constant (a : ℝ) {S : Finset V} (hs : S.Nonempty) :
    coeff (fun _ => a) S = 0 := by
  obtain ⟨v,hv⟩ := hs
  exact ignored hv (fun _ => rfl)

/-- Projection distributes over subtraction. -/
theorem sub (f g : (V → Bool) → ℝ) (S : Finset V) :
    coeff (fun x => f x - g x) S = coeff f S - coeff g S := by
  simp only [coeff,uniformExpect,sub_mul,Finset.sum_sub_distrib,sub_div]

/-- Projection commutes with scalar multiplication. -/
theorem smul (a : ℝ) (f : (V → Bool) → ℝ) (S : Finset V) :
    coeff (fun x => a * f x) S = a * coeff f S := by
  simp only [coeff,mul_assoc,uniformExpect_smul]

/-- Projection commutes with a finite sum. -/
theorem sum {I : Type} (L : Finset I) (f : I → (V → Bool) → ℝ) (S : Finset V) :
    coeff (fun x => ∑ i ∈ L, f i x) S = ∑ i ∈ L, coeff (f i) S := by
  simp only [coeff,uniformExpect,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Projection recovers each coefficient of a prescribed finite
expansion and vanishes off its list of supports. -/
theorem project (L : Finset (Finset V)) (a : Finset V → ℝ) (S : Finset V) :
    coeff (fun x => ∑ R ∈ L, a R * charFun R x) S = if S ∈ L then a S else 0 := by
  rw [sum L (fun R x => a R * charFun R x)]
  simp only [smul,orthogonal,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']

/-- Uniqueness in Theorem 1, with the source character convention. -/
theorem unique {f : (V → Bool) → ℝ} {a : Finset V → ℝ}
    (h : ∀ x, f x = ∑ S, a S * charFun S x) : coeff f = a := by
  rw [funext h]
  funext S
  rw [project,ite_eq_left (Finset.mem_univ _)]

variable {P : Type} [Fintype P] (law : FinDist P)

/-- Averaging the predicate and computing its coefficients commute. -/
theorem average (f : P → (V → Bool) → ℝ) (S : Finset V) :
    coeff (fun x => law.expect (fun p => f p x)) S =
    law.expect (fun p => coeff (f p) S) := by
  unfold FinDist.expect
  rw [sum Finset.univ (fun p x => law.prob p * f p x)]
  simp only [smul]

/-- Equivalence of Definition 3 and the mean-zero condition on
every nonconstant Walsh coefficient. -/
theorem typical_iff (sel : P → Predicate V) :
    IsTypical sel law ↔
      ∀ S : Finset V, S.Nonempty → law.expect (fun p => coeff (sel p).val S) = 0 := by
  let F (x : V → Bool) := law.expect fun p => (sel p).val x - constraintMean (sel p)
  have he (S : Finset V) (hs : S.Nonempty) :
      coeff F S = law.expect (fun p => coeff (sel p).val S) := by
    unfold F
    rw [average law (fun p x => (sel p).val x - constraintMean (sel p))]
    simp only [sub,constant _ hs,sub_zero]
  constructor
  · intro h S hs
    rw [← he S hs,show F = fun _ => 0 from funext h,constant _ hs]
  · intro h x
    change F x = 0
    rw [← inversion F x]
    refine Finset.sum_eq_zero fun S _ => ?_
    rcases S.eq_empty_or_nonempty with hS|hS
    · have h₀ : coeff F ∅ = 0 := by
        unfold F
        rw [average law (fun p x => (sel p).val x - constraintMean (sel p))]
        simp only [sub]
        simp only [empty,uniformExpect_const,constraintMean,sub_self,
          FinDist.expect,mul_zero,Finset.sum_const_zero]
      rw [hS,h₀,zero_mul]
    · rw [he S hS,h S hS,zero_mul]

/-- Each nonconstant projection of a [0,1]-valued predicate is
bounded by one half, just as for XOR. -/
theorem bounded {f : (V → Bool) → ℝ} (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {S : Finset V} (hs : S.Nonempty) : |coeff f S| ≤ 1/2 := by
  have he : coeff f S = coeff (fun x => f x - 1/2) S := by
    rw [sub,constant _ hs,sub_zero]
  rw [he,coeff,uniformExpect,abs_div,abs_of_pos (by positivity : 0 < (Fintype.card (V → Bool):ℝ))]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : V → Bool, (1:ℝ)/2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul,abs_char,mul_one]
      exact abs_le.mpr ⟨by linarith [(h x).1],by linarith [(h x).2]⟩
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

end Qatlib.Papers.QAOACSP16.MainResults.Walsh
