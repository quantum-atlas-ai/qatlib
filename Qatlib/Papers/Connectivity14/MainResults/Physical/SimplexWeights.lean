/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiplicities and the normalized cell coordinates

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

/-- Multiplicity of a cell as a real scalar. -/
def sizes (m : ℕ) : Fin 7 → ℝ :=
  ![1,(m:ℝ)-1,1,(m:ℝ)-1,(m:ℝ)-1,(m:ℝ)-1,((m:ℝ)-1)*(m-2)]

/-- All seven classes are present for M ≥ 3. -/
theorem sizes_pos (hm : 3 ≤ m) (k : Fin 7) : 0 < sizes m k := by
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : 0 < (m:ℝ)-1 := by linarith
  have h₂ : 0 < (m:ℝ)-2 := by linarith
  fin_cases k <;> first | exact one_pos | exact h₁ | exact mul_pos h₁ h₂

/-- Pullback sums are sums against the exact class multiplicities. -/
theorem grouped (u : Vertex m) (g : Fin 7 → ℝ) :
    ∑ v, g (cell u v) = ∑ i, sizes m i * g i := by
  rw [class_counts]
  simp [sizes,Fin.sum_univ_succ]
  ring

/-- The multiplicity formula counts actual vertices, including the
ordered pairs in cell g. -/
theorem counts (u : Vertex m) (k : Fin 7) :
    ((Finset.univ.filter (fun v => cell u v = k)).card:ℝ) = sizes m k := by
  have he := grouped u (fun i => if i = k then 1 else 0)
  simpa [mul_ite] using he

/-- Isometric embedding of the seven normalized amplitudes. -/
def embed (u : Vertex m) (g : EuclideanSpace ℂ (Fin 7)) : Vec m :=
  WithLp.toLp 2 fun v => scaleBack (sizes m) g.ofLp (cell u v)

/-- The normalization is exact in the physical Hilbert space. -/
theorem norm_embed (hm : 3 ≤ m) (u : Vertex m) (g : EuclideanSpace ℂ (Fin 7)) :
    ‖embed u g‖ = ‖g‖ := by
  have he : ∀ k, sizes m k * ‖scaleBack (sizes m) g.ofLp k‖^2 = ‖g k‖^2 := by
    intro k
    have hp := sizes_pos hm k
    simp only [scaleBack,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hp.le]
    rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have hs : ‖embed u g‖^2 = ‖g‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    refine (grouped u (fun k => ‖scaleBack (sizes m) g.ofLp k‖^2)).trans ?_
    exact Finset.sum_congr rfl fun k _ => he k
  nlinarith only [norm_nonneg (embed u g),norm_nonneg g,hs]

/-- The embedding preserves the full seven-dimensional space of cell data. -/
theorem embed_injective (hm : 3 ≤ m) (u : Vertex m) :
    Function.Injective (embed u) := by
  intro g h eq
  have hz : embed u (g-h) = 0 := by
    ext1 v
    have he := congrArg (fun z : Vec m => z v) eq
    change scaleBack (sizes m) g.ofLp (cell u v) = scaleBack (sizes m) h.ofLp (cell u v) at he
    change scaleBack (sizes m) (g-h).ofLp (cell u v) = 0
    simp only [scaleBack,PiLp.sub_apply,mul_sub] at he ⊢
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (norm_eq_zero.mp ((norm_embed hm u _).symm.trans
    (by rw [hz,norm_zero])))

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
