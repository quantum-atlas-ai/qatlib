/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Generator
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Sector
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting arbitrary cells and summing by color

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


variable {I : Type} [Fintype I] {f : I → Fin d} {w : Fin d → ℕ}

/-- A finite coloring has the listed multiplicities. -/
def Counts (f : I → Fin d) (w : Fin d → ℕ) :=
  ∀ c, (Finset.univ.filter fun i => f i = c).card = w c

/-- Sum weighted values over the actual underlying finite type. -/
theorem Counts.sum (h : Counts f w) {K : Type} [CommSemiring K] (g : Fin d → K) :
    ∑ i, g (f i) = ∑ c, (w c:K) * g c := by
  calc
    _ = ∑ i, ∑ c, if f i = c then g c else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter,Finset.sum_const,h c,nsmul_eq_mul]

/-- Equal amplitudes for every test vector certify the exact cell counts. -/
theorem counts_of_sum (h : ∀ g : Fin d → ℂ, ∑ i, g (f i) = ∑ c, (w c:ℂ) * g c) :
    Counts f w := by
  intro c
  have ht := h (fun a => if a = c then 1 else 0)
  have he : ((Finset.univ.filter fun i => f i = c).card:ℂ) = w c := by
    simpa [mul_ite] using ht
  exact_mod_cast he

/-- Counting a union of colors. -/
theorem Counts.union (h : Counts f w) (C : Finset (Fin d)) :
    (Finset.univ.filter (fun i => f i ∈ C)).card = ∑ c ∈ C, w c := by
  have he := h.sum (fun a => if a ∈ C then (1:ℕ) else 0)
  simpa [mul_ite,← Finset.sum_filter] using he

/-- A color occurring twice forces its multiplicity to be at least two. -/
theorem Counts.repeated (h : Counts f w) {a b : I} (hab : a ≠ b) (he : f a = f b) :
    2 ≤ w (f a) := by
  classical
  rw [← h (f a)]
  have hs : ({a,b} : Finset I) ⊆ Finset.univ.filter (fun i => f i = f a) := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [he]
  simpa [hab] using Finset.card_le_card hs

end Qatlib.Papers.WongMultimark16.Search.Physical
