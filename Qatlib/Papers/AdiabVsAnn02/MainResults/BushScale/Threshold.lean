/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The interval containing all low rows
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

/-- Physical vertices at or below a chosen row threshold. -/
def lowSet (n : ℕ) (s r : ℝ) := univ.filter (fun z : Site n => site n z.2 s z.1 ≤ r)

/-- The threshold captures at least one site as soon as it reaches the ground energy. -/
theorem low_nonempty (h : Band n s X) (hr : energy n s X ≤ r) :
    (lowSet n s r).Nonempty := by
  obtain ⟨b,i,hi,hh⟩ := maximize (Critical.amplitude n s X) (Nat.zero_le n)
  have hv := hi.2
  have hp : Peak n s X b i :=
    ⟨hv,hh _ _ hi,hh _ _ ⟨Nat.zero_le _,by omega⟩,fun hl => hh _ _ ⟨Nat.zero_le _,hl⟩⟩
  exact ⟨(b,⟨i,Nat.lt_succ_of_le hv⟩),mem_filter.mpr ⟨mem_univ _,(h.peak hp).trans hr⟩⟩

/-- A low layer on at least one of the two branches. -/
def Near (n : ℕ) (s r : ℝ) (i : ℕ) := i ≤ n ∧ ∃ b, site n i s b ≤ r

/-- Number of layers from the first low site through the last, inclusive. -/
def length (p j : ℕ) : ℝ := (j:ℝ)-p+1

/-- Two endpoints give a sharp enough bound on the number of low sites. -/
theorem low_length (h : (lowSet n s r).Nonempty) :
    ∃ p j, Near n s r p ∧ Near n s r j ∧ p ≤ j ∧
      (∀ z ∈ lowSet n s r, p ≤ z.2.val ∧ z.2.val ≤ j) ∧
      ((lowSet n s r).card:ℝ) ≤ 2*length p j := by
  obtain ⟨u,hu,hl⟩ := exists_min_image (lowSet n s r) (fun z => z.2.val) h
  obtain ⟨v,hv,hr⟩ := exists_max_image (lowSet n s r) (fun z => z.2.val) h
  let p := u.2.val
  let j := v.2.val
  have hp : p ≤ j := hl v hv
  refine ⟨p,j,⟨Nat.le_of_lt_succ u.2.isLt,u.1,(mem_filter.mp hu).2⟩,
    ⟨Nat.le_of_lt_succ v.2.isLt,v.1,(mem_filter.mp hv).2⟩,hp,
    fun z hz => ⟨hl z hz,hr z hz⟩,?_⟩
  have hc : (lowSet n s r).card ≤ ((univ : Finset (Fin 2)) ×ˢ Icc p j).card := by
    apply card_le_card_of_injOn (fun z : Site n => (z.1,z.2.val))
    · exact fun z hz => mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hl z hz,hr z hz⟩⟩
    intro z _ w _ e
    exact Prod.ext (congrArg (fun z : Fin 2 × ℕ => z.1) e) (Fin.ext (congrArg (fun z : Fin 2 × ℕ => z.2) e))
  rw [card_product,card_univ,Fintype.card_fin,Nat.card_Icc] at hc
  have hh : ((lowSet n s r).card:ℝ) ≤ ↑(2*(j+1-p):ℕ) := by exact_mod_cast hc
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : p ≤ j+1),Nat.cast_add,
    Nat.cast_one] at hh
  unfold length
  linarith only [hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
