/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Product

@[expose] public section

/-!
# Exact visible weight of each occupied-count layer
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

open Polynomial
open Matrix
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {A I J : Type} {D r h k l m q : ℕ}

variable [Fintype A] [DecidableEq A] [DecidableEq J] (R : Rows D J A) (z : J × A)


/-- Total absolute coefficient weight of joint words containing exactly
l occupied positions for the fixed purifier word j. -/
def layer (j : Fin r → J) (l : ℕ) :=
  ∑ a : Fin r → A, if count z (zip j a) = l then ∏ i, ‖R.coeff (j i) (a i)‖ else 0

theorem layer_formula (hz : R.coeff z.1 z.2 = 1) (j : Fin r → J) (l : ℕ) :
    layer R z j l =
      (∏ i, forced R z (j i)) *
        (if count z.1 j ≤ l then
          ((r-count z.1 j).choose (l-count z.1 j) : ℝ) * drift R z ^ (l-count z.1 j)
        else 0) := by
  have he := word_coeff (fun i a => ‖R.coeff (j i) a‖)
    (fun i a => bit z (j i,a)) l
  rw [row_poly R z hz,coeff_C_mul,coeff_X_pow_mul',binomial_coeff] at he
  exact he.symm

theorem partition [Fintype I] (h : ℕ) (f : I → ℕ) (w : I → ℝ) :
    (∑ a, if f a ≤ h then w a else 0) =
      ∑ k ∈ Finset.range (h+1), ∑ a, if f a=k then w a else 0 := by
  rw [Finset.sum_comm]
  simp

variable [Fintype J]

theorem row_layers (j : Small z.1 r h) :
    (compressed R z r h).mass j = ∑ l ∈ Finset.range (h+1), layer R z j.val l := by
  change (∑ a : Small z r h, ‖component R j.val a.val‖) = _
  rw [sum_small (n:=r) z h (fun a => ‖component R j.val a‖)]
  let f := fun a : Fin r → J × A => if count z a ≤ h then ‖scalar R a‖ else 0
  calc
    _ = ∑ a, (if labels a = j.val then f a else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : labels a = j.val <;> simp [component,f,ha]
    _ = ∑ a : Fin r → A, f (zip j.val a) := sum_address _ _
    _ = _ := by
      simp only [f,Truncation.scalar,norm_prod,Truncation.zip,layer]
      exact partition h (fun a => count z (Truncation.zip j.val a)) (fun a => ∏ i, ‖R.coeff (j.val i) (a i)‖)

end Qatlib.Papers.LindbladSim16.MainResults.Mass
