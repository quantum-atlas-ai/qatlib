/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elimination of every low-energy simplex eigenmode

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

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

variable {f : Vertex m → ℂ} {R : ℂ}

/-- Summing over all the other labels omits just the current label. -/
theorem others (z : Label m → ℂ) (i : Label m) :
    (∑ j : Arm i, z j.val) = (∑ j, z j) - z i := by
  have hs := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
  have he : (∑ j ∈ Finset.univ.erase i, z j) = ∑ j : Arm i, z j.val :=
    Finset.sum_subtype _ (fun _ => by simp) z
  rw [← he]
  exact eq_sub_of_add_eq hs

/-- The eigenvector equations written with R=M+1−λ. -/
def rowsAgree (f : Vertex m → ℂ) (R : ℂ) :=
  ∀ u, R * f u = row f u.1 + f (flip u)

/-- Conversion from the exact M(M+1)-dimensional eigenproblem. -/
theorem equation (h : weighted (laplacian m) (fun _ => 1) x f) :
    rowsAgree f ((m:ℂ)+1-x) := by
  intro u
  have e := h u
  rw [laplace,Complex.ofReal_one,mul_one] at e
  linear_combination e

/-- Eliminate the reversed vertex. -/
theorem pair (h : rowsAgree f R) (u : Vertex m) :
    (R^2-1) * f u = R * row f u.1 + row f u.2.val := by
  have hv : R * f (flip u) = row f u.2.val + f u := h (flip u)
  linear_combination R * h u + hv

/-- Every clique satisfies the same scalar equation. -/
theorem sum_equation (h : rowsAgree f R) (i : Label m) :
    R * (R - m) * row f i = ∑ p, row f p := by
  have hs : ∑ j : Arm i, (R^2-1) * f ⟨i,j⟩ =
      ∑ j : Arm i, (R * row f i + row f j.val) :=
    Finset.sum_congr rfl fun j _ => pair h ⟨i,j⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    arms,nsmul_eq_mul,others] at hs
  change (R^2-1) * row f i = _ at hs
  linear_combination hs

/-- Away from the four possible resonances every eigenfunction is
constant, even outside the marked-vertex quotient. -/
theorem constant_mode (h : rowsAgree f R)
    (h₀ : R ≠ 0) (hm : R ≠ m) (h₁ : R ≠ 1) (h₂ : R ≠ -1) :
    ∀ u v, f u = f v := by
  have hb : R*(R-m) ≠ 0 := mul_ne_zero h₀ (sub_ne_zero.mpr hm)
  have hp : R^2-1 ≠ 0 := by
    rw [show R^2-1 = (R-1)*(R-(-1)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)
  have he : ∀ i j, row f i = row f j :=
    fun i j => mul_left_cancel₀ hb ((sum_equation h i).trans (sum_equation h j).symm)
  intro u v
  apply mul_left_cancel₀ hp
  rw [pair h u,pair h v,he u.1 v.1,he u.2.val v.2.val]

/-- All nonzero eigenvalues of the full graph occur in the list of four
positive values in the supplemental calculation. -/
theorem classify (h : weighted (laplacian m) (fun _ => 1) x f)
    (hf : f ≠ 0) (hx : x ≠ 0) :
    x = 1 ∨ x = m ∨ x = (m:ℝ)+1 ∨ x = (m:ℝ)+2 := by
  by_contra! hne
  let R := (m:ℂ)+1-x
  have hn : R ≠ 0 := by
    intro he
    apply hne.2.2.1
    apply Complex.ofReal_injective
    push_cast
    unfold R at he
    linear_combination -he
  have hm : R ≠ m := by
    intro he
    apply hne.1
    apply Complex.ofReal_injective
    push_cast
    unfold R at he
    linear_combination -he
  have h₁ : R ≠ 1 := by
    intro he
    apply hne.2.1
    apply Complex.ofReal_injective
    push_cast
    unfold R at he
    linear_combination -he
  have h₂ : R ≠ -1 := by
    intro he
    apply hne.2.2.2
    apply Complex.ofReal_injective
    push_cast
    unfold R at he
    linear_combination -he
  have he := constant_mode (equation h) hn hm h₁ h₂
  apply hf
  funext u
  have hs : row f u.1 = (m:ℂ)*f u := by
    unfold row
    rw [Finset.sum_congr rfl (fun j _ => he ⟨u.1,j⟩ u),Finset.sum_const,
      Finset.card_univ,arms,nsmul_eq_mul]
  have hu := h u
  rw [laplace,hs,he (flip u) u,Complex.ofReal_one,mul_one] at hu
  apply (mul_eq_zero.mp (show (x:ℂ) * f u = 0 from ?_)).resolve_left
    (Complex.ofReal_ne_zero.mpr hx)
  linear_combination -hu

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
