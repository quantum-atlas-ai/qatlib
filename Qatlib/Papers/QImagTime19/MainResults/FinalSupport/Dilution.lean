/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.MarkedComponent

@[expose] public section

/-!
# Dilution of a purification over available physical qubits

Each label is stored once in each of t blocks with amplitude scaled
by 1/√t. A given physical qubit belongs to at most one of the blocks.
Hence the weight it discards is at most 1/t, independently of the
rank of the exceptional marginal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

namespace Encoding

variable {N t : ℕ} (E : Finset (Fin N)) (a : Fin N → State Bool)
  (f : Option ↥E × Fin t ↪ Rest E) {ψ : State (Bits N)}

/-- A fixed logical column loses at most one of its t contributions
upon projecting a single physical site. -/
theorem column_error (X : Matrix (E → Bool) (E → Bool) ℂ) (i : Rest E)
    (d y : E → Bool) :
    ∑ l, ‖rejected E f X i d (y,l)‖^2 ≤ ‖X d y‖^2 * (t:ℝ)⁻¹ := by
  by_cases h : ∃ k : Fin t, layout f (y,k) i = true
  · obtain ⟨k,hk⟩ := h
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp only [rejected,Matrix.of_apply,hk,ite_true,coefficient,norm_mul,mul_pow,
        norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow,Real.sq_sqrt (Nat.cast_nonneg t),le_refl]
    · intro l _ hl
      have he : ¬ layout f (y,l) i = true := fun hh => hl (unique_position f y i hh hk)
      simp [rejected,he]
  · have hz (l : Fin t) : ¬ layout f (y,l) i = true := fun hh => h ⟨l,hh⟩
    have he : ∑ l, ‖rejected E f X i d (y,l)‖^2 = 0 := by
      exact Finset.sum_eq_zero fun l _ => by simp [rejected,hz]
    rw [he]
    positivity

/-- Combining all columns preserves the same bound since the total
squared mass of the amplitude matrix is one. -/
theorem mark_error (ha : ∀ i, ‖a i‖ = 1) (hψ : ‖ψ‖ = 1) (i : Rest E) :
    let χ := encode E a f (root E ψ)
    ‖χ - act (wire i.val (ray (a i))) χ‖^2 ≤ (t:ℝ)⁻¹ := by
  have hx : (root E ψ * (root E ψ)ᴴ).trace = 1 := by
    rw [root_square,marginal_eq]
    exact RegisterAlignment.trace_one _ hψ
  rw [mass] at hx
  have hx' : ∑ d, ∑ y, ‖root E ψ d y‖^2 = 1 := by exact_mod_cast hx
  have hm := difference E a f (root E ψ) ha i
  dsimp only at hm ⊢
  rw [hm,state_norm_sq,isometric_mass _
    (rows_coisometry (fun k : Rest E => ha k) (layout f))]
  calc
    _ ≤ ∑ d, ∑ y, ‖root E ψ d y‖^2 * (t:ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun y _ => column_error E f _ i d y
    _ = _ := by simp only [← Finset.sum_mul,hx',one_mul]

/-- The same projection tolerance works for every physical site
outside the exceptional marginal. -/
theorem projection_error (ha : ∀ i, ‖a i‖ = 1) (hψ : ‖ψ‖ = 1)
    {i : Fin N} (hi : i ∉ E) :
    let χ := encode E a f (root E ψ)
    ‖χ - act (wire i (ray (a i))) χ‖ ≤ Real.sqrt ((t:ℝ)⁻¹) :=
  Real.le_sqrt_of_sq_le (mark_error E a f ha hψ ⟨i,hi⟩)

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
