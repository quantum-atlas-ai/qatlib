/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.AppendixFixed
public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Upper bounds for the selected and remaining measured terms

A two-sided estimate records the size of the actual truncated
response. Its difference from the full measured excess is bounded by
the sum of all unselected remainders.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open Readout Estimate PredicateFour.CSPFamily

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} (T : Selection F) {D k : ℕ}
variable (ht : F.Typical) (hb : F.BooleanValues) (hw : F.BoundedArity k)
variable (hd : F.BoundedDegree (D+1)) (hD : 0 < D)

/-- Expected selected score at one label in the original measurement. -/
def retained (β : ℝ) (D : ℕ) (i : Fin F.m) :=
  T.drive.contribution i (T.coefficient i) (phaseAngle D) (T.pick i) β

include ht hb hw hd hD

/-- The per-label retained term is at most a constant times 1/√D. -/
theorem retained_upper (β : ℝ) (i : Fin F.m) :
    |T.retained β D i| ≤ ((2:ℝ)^k + Estimate.error k)/Real.sqrt D := by
  let g := phaseAngle D
  let f (L : Finset V) := weight β (T.pick i) L *
    Estimate.main T.drive i (T.coefficient i) g (T.pick i) L
  obtain ⟨hp,hu,he,_⟩ := phase_scale hD
  have hv : (T.pick i).card ≤ k := (Finset.card_le_card (T.inside i)).trans (hw i)
  have ha : ∀ p, |T.coefficient i p| ≤ 1 :=
    fun p => (T.bounded hb i p).trans (by norm_num)
  have h (L : Finset V) : ‖f L‖ ≤ g := by
    unfold f
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (weight_unit _ _ _)).trans ?_
    unfold Estimate.main
    split
    · obtain ⟨_,hn,h₁⟩ := attenuation_range (T.bounded hb) hp.le hu (T.drive.rest i L)
      rw [Estimate.response,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn]
      exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans
        (moment_bound (T.bounded hb) ha hp.le i)
    · exact (norm_zero.le.trans hp.le)
  have hs : ‖∑ L ∈ (T.pick i).powerset, f L‖ ≤ (2:ℝ)^k*g := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun L _ => h L).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hv) hp.le
  have ha' : ‖(T.retained β D i:ℂ) - ∑ L ∈ (T.pick i).powerset, f L‖ ≤
      Estimate.error k * g^2 := by
    rw [Estimate.error,mul_assoc]
    exact contribution_error (T.bounded hb) (T.centered ht) (T.degree hd) ha
      (T.centered ht i) hp.le hu he.le hv β
  have hn := (norm_le_norm_sub_add (T.retained β D i:ℂ) _).trans (add_le_add ha' hs)
  rw [Complex.norm_real,Real.norm_eq_abs] at hn
  refine hn.trans ?_
  rw [div_eq_mul_one_div]
  have hgg : g^2 ≤ g := by rw [sq];exact mul_le_of_le_one_right hp.le hu
  change _ ≤ _ * g
  linarith only [mul_le_mul_of_nonneg_left hgg (error_pos k).le]

/-- Accumulated unselected contribution in a full predicate measurement. -/
theorem remainder_size (β : ℝ) (i : Fin F.m) :
    |F.instanceLaw.expect (T.increment β (phaseAngle D) i) - T.retained β D i| ≤
      slack k / D := by
  let L := (F.scope i).powerset.erase ∅
  have hl : T.pick i ∈ L :=
    Finset.mem_erase.mpr ⟨(T.active i).ne_empty,Finset.mem_powerset.mpr (T.inside i)⟩
  let f (S : Finset V) := T.drive.contribution i (factor F i S) (phaseAngle D) S β
  rw [contribution_sum]
  change |(∑ S ∈ L, f S) - f (T.pick i)| ≤ _
  rw [← Finset.sum_erase_eq_sub hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ L.erase (T.pick i), Estimate.error k / D := by
      refine Finset.sum_le_sum fun S hs => ?_
      obtain ⟨hne,h⟩ := Finset.mem_erase.mp hs
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
      exact T.remainder ht hb hw hd hD i (Finset.nonempty_iff_ne_empty.mpr hn)
        (Finset.mem_powerset.mp hm) hne β
    _ ≤ _ := by
      have hc : (L.erase (T.pick i)).card ≤ 2^k := by
        refine (Finset.card_le_card (Finset.erase_subset _ _)).trans
          ((Finset.card_le_card (Finset.erase_subset _ _)).trans ?_)
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by decide) (hw i)
      rw [Finset.sum_const,nsmul_eq_mul,slack,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (div_nonneg (error_pos k).le (Nat.cast_nonneg _))

end Qatlib.Papers.QAOACSP16.MainResults.Selection
