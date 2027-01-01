/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Rows

@[expose] public section

/-!
# No full joint enumeration for the compressed normalization

The total squared row mass is a sum over possible jump counts. The
conditional weights only require the squared coefficient mass of each
original nonblank row and a single aggregate drift weight.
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


theorem counted [Fintype I] [DecidableEq I] (u : I) (w : I → ℝ) (hu : w u = 1)
    (r h : ℕ) (g : ℕ → ℝ) :
    (∑ j : Small u r h, (∏ i, w (j.val i)) * g (count u j.val)) =
      ∑ k ∈ Finset.range (h+1), (r.choose k:ℝ) * ((∑ x, w x)-1)^k * g k := by
  let f (j : Fin r → I) := (∏ i, w (j i)) * g (count u j)
  rw [sum_small u h f,partition h (count u) f]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←count_law u w hu,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : count u j = k <;> simp [hj,f]

/-- Sum over jump counts. The free positions produce two copies of the
truncated binomial factor when a row amplitude is squared. -/
def normalization (x y : ℝ) (r h : ℕ) :=
  ∑ k ∈ Finset.range (h+1), (r.choose k:ℝ) * y^k *
    freeMass x (r-k) (h-k) ^ 2

variable [Fintype J]

/-- Total mass of the nonblank rows. -/
def activity := (∑ j, forced R z j ^ 2) - 1

theorem weight (hz : R.coeff z.1 z.2 = 1) (r h : ℕ) :
    (compressed R z r h).weight = normalization (drift R z) (activity R z) r h := by
  rw [Rows.weight]
  simp only [mass R z hz,mul_pow,←Finset.prod_pow]
  exact counted z.1 (fun j => forced R z j ^ 2) (by simp [forced]) r h
    (fun k => freeMass (drift R z) (r-k) (h-k)^2)

end Qatlib.Papers.LindbladSim16.MainResults.Mass
