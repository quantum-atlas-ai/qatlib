/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduction to an interval between two true local maxima
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

variable {m : ℕ} {M : ℝ}

/-- Uniform comparison condition over ordered peaks of the transformed state. -/
def PeakControl (n : ℕ) (s : ℝ) (X : Shape) (M : ℝ) :=
  ∀ b c i j, i < j → Peak n s X b i → Peak n s X c j → Passage n s X i j M

/-- A maximum to the left of a cut either occurs at its endpoint or gives a full peak. -/
theorem left_peak (X : Shape) (s : ℝ) (hk : k < n) :
    ∃ b i, i ≤ k ∧ (i = k ∨ Peak n s X b i) ∧
    ∀ c p, p ≤ k → amplitude n s X c p ≤ amplitude n s X b i := by
  obtain ⟨b,i,hi,he⟩ := maximize (amplitude n s X) (Nat.zero_le k)
  refine ⟨b,i,hi.2,?_,fun c p hp => he c p ⟨Nat.zero_le _,hp⟩⟩
  rcases hi.2.eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr ⟨h.le.trans hk.le,he _ _ hi,he _ _ ⟨Nat.zero_le _,by omega⟩,
    fun _ => he _ _ ⟨Nat.zero_le _,h⟩⟩

/-- The analogous statement for the right side, including the terminal weight. -/
theorem right_peak (X : Shape) (s : ℝ) (hk : k < n) :
    ∃ c j, k < j ∧ j ≤ n ∧ (j = k+1 ∨ Peak n s X c j) ∧
    ∀ b p, k < p → p ≤ n → amplitude n s X b p ≤ amplitude n s X c j := by
  obtain ⟨c,j,hj,he⟩ := maximize (amplitude n s X) (show k+1 ≤ n from hk)
  refine ⟨c,j,hj.1,hj.2,?_,fun b p hp hp' => he b p ⟨hp,hp'⟩⟩
  rcases hj.1.eq_or_lt with h|h
  · exact Or.inl h.symm
  have hh := hj.2
  exact Or.inr ⟨hh,he _ _ hj,he _ _ ⟨by omega,by omega⟩,
    fun hl => he _ _ ⟨by omega,hl⟩⟩

/-- For every cut, the whole amplitude on at least one side is polynomially
controlled by that side's endpoint on branch one. -/
theorem Band.one_side (g : Band n s X) (hk : k < n)
    (hm : 0 < m) (hd : M ≤ m) (hM : M+M*m < chooseTwo m) (h : PeakControl n s X M) :
    (∀ b i, i ≤ k → X b i ≤ N n^(5+3*m)*X 1 k) ∨
    (∀ c j, k < j → j ≤ n → X c j ≤ N n^(5+3*m)*X 1 (k+1)) := by
  obtain ⟨b,i,hi,hl,hu⟩ := left_peak X s hk
  obtain ⟨c,j,hj,hn,hr,hv⟩ := right_peak X s hk
  have he (ht : amplitude n s X b i ≤ N n^(4+3*m)*X 1 k) :
      ∀ a p, p ≤ k → X a p ≤ N n^(5+3*m)*X 1 k := by
    intro a p hp
    have hh : X a p ≤ N n^1*amplitude n s X b i := by
      rw [pow_one]
      exact (g.compare (hp.trans hk.le) a).1.trans
        (mul_le_mul_of_nonneg_left (hu a p hp) (size_pos n).le)
    rw [show 5+3*m = 1+(4+3*m) by omega]
    exact power_comp hh ht
  rcases hl with rfl|hl
  · apply Or.inl
    apply he
    have ht := g.switch hk.le b 1
    rw [off_amplitude] at ht
    exact power_weaken ht (g.pos _ _).le (by omega)
  rcases hr with rfl|hr
  · refine Or.inr ?_
    intro a p hp hp'
    have hh : X a p ≤ N n^1*amplitude n s X c (k+1) := by
      rw [pow_one]
      exact (g.compare hp' a).1.trans
        (mul_le_mul_of_nonneg_left (hv a p hp hp') (size_pos n).le)
    have ht := g.switch hn c 1
    rw [off_amplitude] at ht
    exact power_weaken (power_comp hh ht) (g.pos _ _).le (by omega)
  exact Or.inl (he (g.pass hi hj hn hm hd hM (h b c i j (hi.trans_lt hj) hl hr) b))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
