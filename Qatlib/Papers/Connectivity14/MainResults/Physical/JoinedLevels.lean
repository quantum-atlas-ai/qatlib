/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLaplacian
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Gap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reduction of low eigenmodes using the actual vertex degrees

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

variable {f : Vertex m → ℂ}

/-- Ordinary and bridge vertices may have different weights. -/
def weights (j : Fin m) (a b : ℝ) (v : Vertex m) : ℝ := if v.2 = j then b else a

/-- Pointwise action of the combinatorial Laplacian. -/
theorem laplace_at (j : Fin m) (f : Vertex m → ℂ) (p : Bool) (i : Fin m) :
    (laplacian j *ᵥ f) (p,i) =
      (m:ℂ) * f (p,i) - (∑ l, f (p,l)) +
        if i = j then f (p,j) - f (!p,j) else 0 := by
  have hb := block_action (WithLp.toLp 2 f) p i
  have hc := bridge_action (WithLp.toLp 2 f) p i j
  rw [at_vertex] at hb hc
  change (block m *ᵥ f) (p,i) = ∑ l, f (p,l) at hb
  change (bridge j *ᵥ f) (p,i) = if i = j then f (!p,j) else 0 at hc
  rw [laplacian,sub_mulVec,Pi.sub_apply,mulVec_diagonal,degree]
  rw [adjacency,add_mulVec,sub_mulVec,one_mulVec,Pi.add_apply,Pi.sub_apply,hb,hc]
  by_cases hi : i = j
  · subst i
    simp
    ring
  · simp [hi]
    ring

/-- On ordinary vertices the row sum gives a common equation. -/
theorem ordinary (hw : weighted (laplacian j) (weights j a b) x f)
    (p : Bool) (hi : i ≠ j) :
    (((m:ℝ) - a*x:ℝ):ℂ) * f (p,i) = ∑ l, f (p,l) := by
  have he := hw (p,i)
  simp only [laplace_at,weights,ite_eq_right hi,add_zero] at he
  push_cast
  linear_combination he

/-- Reconstruct a candidate mode from its values on the two sets of
ordinary vertices and the ratio of endpoint to ordinary amplitude. -/
def profile (j : Fin m) (c : ℝ) (z : Bool → ℂ) (v : Vertex m) :=
  if v.2 = j then (c:ℂ) * z v.1 else z v.1

/-- Clique sum of amplitudes with a single exceptional entry. -/
theorem sum_profile (j : Fin m) (c : ℝ) (z : Bool → ℂ) (p : Bool) :
    (∑ i, profile j c z (p,i)) = ((m:ℂ)-1+c)*z p := by
  have hs : ∀ i, profile j c z (p,i) = z p + if i = j then (c-1:ℂ)*z p else 0 := by
    intro i
    by_cases h : i = j
    · simp [profile,h]
      ring
    · simp [profile,h]
  simp only [hs,Finset.sum_add_distrib]
  simp
  ring

/-- At energies below 1/a all ordinary vertices in the same clique
have identical eigenvector amplitudes. The bridge values are then forced. -/
theorem recover (hm : 2 ≤ m) (hi : i ≠ j) (hx : a*x < 1)
    (hw : weighted (laplacian j) (weights j a b) x f) :
    f = profile j (1-a*x) (fun p => f (p,i)) := by
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : (((m:ℝ)-a*x:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ho : ∀ p l, l ≠ j → f (p,l) = f (p,i) :=
    fun p _ hl => mul_left_cancel₀ hc ((ordinary hw p hl).trans (ordinary hw p hi).symm)
  funext ⟨p,l⟩
  by_cases hl : l = j
  · subst l
    have hs : ∀ l, f (p,l) = f (p,i) + if l = j then f (p,j)-f (p,i) else 0 := by
      intro l
      by_cases h : l = j
      · simp [h]
      · rw [ite_eq_right h,add_zero,ho p l h]
    have he := ordinary hw p hi
    rw [Finset.sum_congr rfl (fun l _ => hs l),Finset.sum_add_distrib] at he
    simp at he
    simp only [profile]
    push_cast
    linear_combination -he
  · exact (ho p l hl).trans (by simp [profile,hl])

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
