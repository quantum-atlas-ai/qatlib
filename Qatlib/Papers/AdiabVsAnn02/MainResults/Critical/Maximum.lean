/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite contact selection for scalar comparison functions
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

/-- Maximum over both branches and an integer interval of indices. -/
theorem maximize (F : Shape) (hij : i ≤ j) :
    ∃ b k, k ∈ Set.Icc i j ∧ ∀ c p, p ∈ Set.Icc i j → F c p ≤ F b k := by
  let A : Finset (Fin 2 × ℕ) := univ ×ˢ Icc i j
  have ha : A.Nonempty := ⟨(0,i),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨le_rfl,hij⟩⟩⟩
  obtain ⟨⟨b,k⟩,hk,h⟩ := exists_max_image A (fun z => F z.1 z.2) ha
  refine ⟨b,k,mem_Icc.mp (mem_product.mp hk).2,?_⟩
  exact fun c p hp => h (c,p) (mem_product.mpr ⟨mem_univ _,mem_Icc.mpr hp⟩)

/-- Maximizing the ratio of any trial vector to the positive transformed amplitude,
in a form free of denominators. -/
theorem Band.max_ratio (h : Band n s X) (f : ℕ → ℝ) (hij : i ≤ j) :
    ∃ b k, k ∈ Set.Icc i j ∧ ∀ c p, p ∈ Set.Icc i j →
      f p*amplitude n s X b k ≤ f k*amplitude n s X c p := by
  obtain ⟨b,k,hk,he⟩ := maximize (fun c p => f p/amplitude n s X c p) hij
  refine ⟨b,k,hk,fun c p hp => ?_⟩
  exact (div_le_div_iff₀ (h.positive c p) (h.positive b k)).mp (he c p hp)

/-- An interior maximizing ratio necessarily satisfies all three comparisons. -/
theorem contact_of_max {f : ℕ → ℝ} (hk : k ∈ Set.Ioo i j)
    (he : ∀ b p, p ∈ Set.Icc i j → f p*amplitude n s X c k ≤ f k*amplitude n s X b p) :
    Contact n s X f c k := by
  obtain ⟨hi,hj⟩ := hk
  exact ⟨he c.rev k ⟨hi.le,hj.le⟩,he c (k-1) ⟨by omega,by omega⟩,
    he c (k+1) ⟨by omega,by omega⟩⟩

/-- A positive test inside an interval with two zero endpoints has an interior contact. -/
theorem Band.touch (h : Band n s X) {f : ℕ → ℝ} (hi : f i = 0) (hj : f j = 0)
    (hk : k ∈ Set.Icc i j) (hp : 0 < f k) :
    ∃ b p, p ∈ Set.Ioo i j ∧ Contact n s X f b p := by
  obtain ⟨b,p,hh,he⟩ := h.max_ratio f (hk.1.trans hk.2)
  have ht := (mul_pos hp (h.positive b p)).trans_le (he 0 k hk)
  have hx := pos_of_mul_pos_left ht (h.positive 0 k).le
  have hu : p ∈ Set.Ioo i j :=
    ⟨hh.1.lt_of_ne fun e => hx.ne' (e ▸ hi),hh.2.lt_of_ne fun e => hx.ne' (e.symm ▸ hj)⟩
  exact ⟨b,p,hu,contact_of_max hu he⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
