/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLabel
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The five actual vertex classes of the marked joined graph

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

/-- Class labels a,b,c,d,e of Fig. 2 in this order. -/
def cell (j i : Fin m) (v : Vertex m) : Fin 5 :=
  if v.1 then (if v.2 = j then 3 else 4)
  else if v.2 = i then 0 else if v.2 = j then 2 else 1

/-- The unique marked vertex is class a. -/
theorem red (j i : Fin m) (v : Vertex m) : cell j i v = 0 ↔ v = (false,i) := by
  rcases v with ⟨_ | _,l⟩ <;> unfold cell <;> split_ifs <;> grind

variable {F : Type} [CommRing F]

/-- Sum over the marked clique. -/
theorem marked_sum (hi : i ≠ j) (g : Fin 5 → F) :
    ∑ l, g (cell j i (false,l)) = g 0 + g 2 + ((m:F)-2)*g 1 := by
  simp only [cell,Bool.false_eq_true,ite_false,apply_ite g]
  rw [Simplex.two_changes hi,Fintype.card_fin]

/-- Sum over the opposite clique. -/
theorem other_sum (j i : Fin m) (g : Fin 5 → F) :
    ∑ l, g (cell j i (true,l)) = g 3 + ((m:F)-1)*g 4 := by
  simp only [cell,ite_true,apply_ite g]
  rw [Simplex.one_change,Fintype.card_fin]

/-- The actual class sizes. -/
def sizes (m : ℕ) : Fin 5 → ℝ := ![1,(m:ℝ)-2,1,1,(m:ℝ)-1]

/-- Every class is nonempty from N=6 onwards. -/
theorem sizes_pos (hm : 3 ≤ m) (k : Fin 5) : 0 < sizes m k := by
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : 0 < (m:ℝ)-1 := by linarith
  have h₂ : 0 < (m:ℝ)-2 := by linarith
  fin_cases k <;> first | exact one_pos | exact h₁ | exact h₂

/-- Class sum identity including both bridge endpoints. -/
theorem grouped (hi : i ≠ j) (g : Fin 5 → ℝ) :
    ∑ v, g (cell j i v) = ∑ k, sizes m k*g k := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,other_sum,marked_sum hi]
  simp [sizes,Fin.sum_univ_succ]
  ring

/-- Multiplicities count physical vertices. -/
theorem counts (hi : i ≠ j) (k : Fin 5) :
    ((Finset.univ.filter (fun v => cell j i v = k)).card:ℝ) = sizes m k := by
  simpa [mul_ite] using grouped hi (fun x => if x = k then 1 else 0)

/-- Pull back per-vertex data through the five cell labels. -/
def pull (j i : Fin m) (g : Fin 5 → ℂ) (v : Vertex m) := g (cell j i v)

/-- Normalized physical embedding of the five-color basis. -/
def embed (j i : Fin m) (g : EuclideanSpace ℂ (Fin 5)) : Vec m :=
  WithLp.toLp 2 (pull j i (scaleBack (sizes m) g.ofLp))

/-- The five normalized class states are an isometric coordinate system. -/
theorem norm_embed (hm : 3 ≤ m) (hi : i ≠ j) (g : EuclideanSpace ℂ (Fin 5)) :
    ‖embed j i g‖ = ‖g‖ := by
  have he : ∀ k, sizes m k * ‖scaleBack (sizes m) g.ofLp k‖^2 = ‖g k‖^2 := by
    intro k
    have hp := sizes_pos hm k
    simp only [scaleBack,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hp.le]
    rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have hs : ‖embed j i g‖^2 = ‖g‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine (grouped hi (fun k => ‖scaleBack (sizes m) g.ofLp k‖^2)).trans ?_
    exact Finset.sum_congr rfl fun k _ => he k
  nlinarith only [norm_nonneg (embed j i g),norm_nonneg g,hs]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
