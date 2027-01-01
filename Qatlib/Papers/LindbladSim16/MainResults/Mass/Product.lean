/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Generating

@[expose] public section

/-!
# The polynomial for a fixed purifier word

A nonblank purifier label forces an occupied position. At every other
position the indicator either stays blank with weight one or contributes
the residual mass from that row.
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


/-- Only nonblank rows contribute to the forced factor. -/
def forced (j : J) := if j=z.1 then (1:ℝ) else R.mass j

/-- Total weight of the terms other than the identity in the blank row. -/
def drift := R.mass z.1 - 1

theorem factor (hz : R.coeff z.1 z.2 = 1) (j : J) :
    (∑ a, C ‖R.coeff j a‖ * (X : Polynomial ℝ)^bit z (j,a)) =
      C (forced R z j) * (if j=z.1 then binomial (drift R z) else X) := by
  by_cases hj : j=z.1
  · subst j
    have hb (a : A) : bit z (z.1,a) = bit z.2 a := by
      rcases z with ⟨i,x⟩
      simp [bit]
    simp only [hb,forced,ite_true,map_one,one_mul]
    exact one_site z.2 (fun a => ‖R.coeff z.1 a‖) (by rw [hz,norm_one])
  · have hb (a : A) : bit z (j,a) = 1 :=
      ite_eq_right (fun h => hj (congrArg Prod.fst h))
    simp only [hb,pow_one,←Finset.sum_mul,←map_sum,forced,ite_eq_right hj]
    rfl

omit [Fintype A] [DecidableEq A] in
theorem count_pair (z : J) (j : Fin r → J) (u v : Polynomial ℝ) :
    (∏ i, if j i = z then u else v) = v^(count z j) * u^(r-count z j) := by
  have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (p:=fun i => j i = z)
  rw [Finset.card_univ,Fintype.card_fin] at he
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,count_support,mul_comm]
  simp only [Ne]
  congr 2
  omega

theorem row_poly (hz : R.coeff z.1 z.2 = 1) (j : Fin r → J) :
    (∏ i, ∑ a, C ‖R.coeff (j i) a‖ * (X : Polynomial ℝ)^bit z (j i,a)) =
      C (∏ i, forced R z (j i)) *
        (X^(count z.1 j) * binomial (drift R z)^(r-count z.1 j)) := by
  simp only [factor R z hz,Finset.prod_mul_distrib,←map_prod,count_pair]

end Qatlib.Papers.LindbladSim16.MainResults.Mass
