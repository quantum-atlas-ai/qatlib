/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two algebraic connectivities of joined cliques

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- There is a unique zero mode up to scalar multiplication. -/
theorem kernel (hm : 2 ≤ m) (j : Fin m) (a b : ℝ) {f : Vertex m → ℂ}
    (hw : weighted (laplacian j) (weights j a b) 0 f) :
    ∃ c : ℂ, ∀ v, f v = c := by
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; exact hm) j
  let z := fun p => f (p,i)
  have eq : f = profile j (1-a*0) z := recover hm hi (by simp) hw
  have he := (endpoint_iff j a b 0 z).mp (eq ▸ hw)
  have hs : secular m a b 0 ≠ 0 := by unfold secular; linarith
  have hz := balanced he hs
  refine ⟨z true,fun v => ?_⟩
  rw [eq]
  rcases v with ⟨_ | _,l⟩ <;> simp [profile,hz]

/-- The first odd mode is the first positive eigenmode of the full
weighted graph. There is no assumption of symmetry on the competing modes. -/
theorem first (hm : 2 ≤ m) (j : Fin m) (ha : 0 < a) (hb : 0 < b) (hu : b ≤ 2*a) :
    ∃ x, IsLeast (levels (laplacian j) (weights j a b)) x ∧
      secular m a b x = 0 ∧ 2/(((m:ℝ)+3)*a) ≤ x ∧ x ≤ 2/(((m:ℝ)+1)*a) := by
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; exact hm) j
  obtain ⟨x,hp,hx,he⟩ := low_root hm ha b
  refine ⟨x,⟨level hi hp he,?_⟩,he,root_bounds ha hb hu hp hx he⟩
  rintro y ⟨hy,f,hf,hw⟩
  by_contra! lt
  have hs := before_root hm ha hb hu hx he lt
  exact hf (excluded hm hi ha hb ((mul_lt_mul_of_pos_left lt ha).trans hx) hy.ne' hs.ne' hw)

/-- The true (irregular) degree function. -/
def degrees (j : Fin m) := weights j ((m:ℝ)-1) m

/-- Bridge vertices have degree m and all others have degree m-1. -/
theorem degrees_eq (j : Fin m) (v : Vertex m) :
    (degrees j v:ℂ) = ∑ w, adjacency j v w := by
  rw [degree]
  by_cases h : v.2 = j <;> simp [degrees,weights,h]

/-- Exact quadratic and two-sided order-1/m estimate for the unnormalized
algebraic connectivity. -/
theorem algebraic (hm : 2 ≤ m) (j : Fin m) :
    ∃ x, Gap (laplacian j) x ∧
      x^2-((m:ℝ)+2)*x+2 = 0 ∧ 1/(2*(m:ℝ)) ≤ x ∧ x ≤ 2/(m:ℝ) := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  obtain ⟨x,hg,he,hl,hu⟩ := first hm j (a:=1) (b:=1) one_pos one_pos (by norm_num)
  have hw : weights j 1 1 = fun _ => 1 := by funext v; simp [weights]
  rw [hw] at hg
  refine ⟨x,hg,?_,?_,?_⟩
  · unfold secular at he
    linarith
  · exact le_trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hl
  · exact le_trans hu ((div_le_div_iff₀ (by positivity) hp).mpr (by linarith))

/-- Normalization uses both degrees. In particular the small eigenvalue
has order 1/m². -/
theorem normalized_gap (hm : 2 ≤ m) (j : Fin m) :
    ∃ x, Gap (normalized (laplacian j) (degrees j)) x ∧
      ((m:ℝ)-1)*m*x^2 - ((m:ℝ)^2+m-1)*x + 2 = 0 ∧
        1/(m:ℝ)^2 ≤ x ∧ x ≤ 3/(m:ℝ)^2 := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have ha : 0 < (m:ℝ)-1 := by linarith
  have hd : ∀ i, 0 < degrees j i := by
    intro i
    unfold degrees weights
    split
    · exact hp
    · exact ha
  obtain ⟨x,hg,he,hl,hu⟩ := first hm j ha hp (by linarith)
  refine ⟨x,?_,?_,?_,?_⟩
  · rwa [Gap,normalized_levels _ hd]
  · unfold secular at he
    linarith
  · refine le_trans ?_ hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine le_trans hu ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
