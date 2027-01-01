/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed-factor comparison on the first half of a controlled interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- Double the distance to the pin and include one extra endpoint. -/
def beyond (i j : ℕ) := j+(j-i)+1

/-- The comparison ratio with a descending power is maximized at the initial layer,
provided all its possible interior contacts have been excluded. -/
theorem power_max (h : Band n s X) (hik : i ≤ k) (hk : k+1 ≤ n)
    (hm : 0 < m) (hM : M+M*m < chooseTwo m)
    (hc : ∀ b p, i < p → p < k+1 → Controlled n s X b p ((↑(k+1:ℕ):ℝ)-i) M) :
    ∃ b, ∀ c l, l ∈ Set.Icc i (k+1) →
        testPower k m l*Critical.amplitude n s X b i ≤
        testPower k m i*Critical.amplitude n s X c l := by
  obtain ⟨b,p,hp,he⟩ := h.max_ratio (testPower k m) (show i ≤ k+1 by omega)
  have ht := he 1 k ⟨hik,Nat.le_succ _⟩
  have hf : testPower k m k = 1 := by rw [testPower,add_sub_cancel_left,one_pow]
  rw [hf,one_mul] at ht
  have hpk : p ≤ k := by
    by_contra! hu
    have hh : p = k+1 := hp.2.antisymm hu
    have hz : testPower k m p = 0 := by
      rw [hh,testPower,Nat.cast_succ,sub_self,zero_pow hm.ne']
    rw [hz,zero_mul] at ht
    exact (h.positive b p).not_ge ht
  have hpi : i = p := hp.1.eq_of_not_lt (fun hip =>
    h.no_contact hip hpk (Nat.lt_succ_self _) hk hM (hc b p hip (by omega))
      (contact_of_max (show p ∈ Set.Ioo i (k+1) from ⟨hip,by omega⟩) he))
  subst p
  exact ⟨b,he⟩

/-- Comparison up to the pin costs at most 2 to a fixed power if
an extra interval of equal length has controlled rows. -/
theorem reach (h : Band n s X) (hij : i ≤ j) (hk : beyond i j ≤ n)
    (hm : 0 < m) (hM : M+M*m < chooseTwo m)
    (hc : ∀ b p, i < p → p < beyond i j →
      Controlled n s X b p ((beyond i j:ℝ)-i) M) :
    ∃ b, ∀ l, i ≤ l → l ≤ j → Critical.amplitude n s X b i ≤ 2^m*X 1 l := by
  let k := j+(j-i)
  obtain ⟨b,hb⟩ := power_max h (show i ≤ k by unfold k;omega) hk hm hM hc
  refine ⟨b,?_⟩
  intro l hl hr
  have ht := hb 1 l ⟨hl,by unfold k;omega⟩
  rw [off_amplitude,testPower,testPower] at ht
  have h₁ : (l:ℝ) ≤ j := by exact_mod_cast hr
  have h₂ : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h₃ : (k:ℝ) = j+((j:ℝ)-i) := by unfold k;rw [Nat.cast_add,Nat.cast_sub hij]
  have hp : 0 < (k:ℝ)+1-l := by linarith only [h₁,h₂,h₃]
  have he : (k:ℝ)+1-i ≤ 2*(k+1-l) := by linarith only [h₁,h₂,h₃]
  have hh := pow_le_pow_left₀ (by linarith only [h₂,h₃] : 0 ≤ (k:ℝ)+1-i) he m
  rw [mul_pow] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp m)
  exact ht.trans ((mul_le_mul_of_nonneg_right hh (h.pos 1 l).le).trans_eq (by ring))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
