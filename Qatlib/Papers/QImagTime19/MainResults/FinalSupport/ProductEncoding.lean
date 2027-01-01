/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Axis
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Product encoding of a purification register

Represent each label and repetition by a distinct bit string in the
orthonormal product frame. Equal amplitudes over the repetitions keep
all logical columns orthonormal. This step works for any injective
placement of the bit strings on the available physical coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

namespace Encoding

variable {G D : Type} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D] {t : ℕ}

/-- Choose a basis column at each physical site. -/
def word (a : G → State Bool) (j : G → Bool) (x : G → Bool) : ℂ :=
  ∏ i, frame (a i) (x i) (j i)

/-- Distinct strings label orthogonal product states. -/
theorem orthogonal {a : G → State Bool} (ha : ∀ i, ‖a i‖ = 1) (j k : G → Bool) :
    ∑ x, word a j x * star (word a k x) = if j = k then 1 else 0 := by
  have h (i : G) : (frame (a i))ᴴ * frame (a i) = 1 :=
    Unitary.star_mul_self_of_mem (frame_unitary (ha i))
  calc
    _ = ∏ i, ((frame (a i))ᴴ * frame (a i)) (k i) (j i) := by
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,word,star_prod,
        Finset.prod_mul_distrib,Fintype.prod_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      simp only [h,Matrix.one_apply]
      by_cases he : j = k
      · subst k
        simp
      · rw [ite_eq_right he]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp he
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm hi))

/-- Rows indexed by a logical label and its repetition number. -/
def rows (a : G → State Bool) (f : D × Fin t ↪ (G → Bool)) :=
  Matrix.of fun i => word a (f i)

omit [Fintype D] in
theorem rows_coisometry {a : G → State Bool} (ha : ∀ i, ‖a i‖ = 1)
    (f : D × Fin t ↪ (G → Bool)) : rows a f * (rows a f)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rows,Matrix.of_apply,
    orthogonal ha,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq]

/-- Equal amplitudes on the t repetitions of each column. -/
def spread (t : ℕ) (D : Type) [DecidableEq D] : Matrix D (D × Fin t) ℂ :=
  Matrix.of fun x y => if x = y.1 then ((Real.sqrt t : ℂ))⁻¹ else 0

theorem spread_coisometry (ht : 0 < t) : spread t D * (spread t D)ᴴ = 1 := by
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  have hc : (t : ℂ) * ((Real.sqrt t : ℂ))⁻¹ * ((Real.sqrt t : ℂ))⁻¹ = 1 := by
    have hs : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt hp.le
    have hne : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    field_simp
    exact hs.symm
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simpa [spread,ite_mul, mul_assoc] using hc
  · simp [spread,ite_mul,hij,Ne.symm hij]

/-- The isometric encoding, stored with one row per logical label. -/
def code (a : G → State Bool) (f : D × Fin t ↪ (G → Bool)) : Matrix D (G → Bool) ℂ :=
  spread t D * rows a f

theorem coisometry {a : G → State Bool} (ha : ∀ i, ‖a i‖ = 1) (ht : 0 < t)
    (f : D × Fin t ↪ (G → Bool)) : code a f * (code a f)ᴴ = 1 := by
  rw [code,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rows a f),
    rows_coisometry ha f, Matrix.one_mul, spread_coisometry ht]

/-- A label in a specified repetition carries one scaled logical column. -/
theorem coefficient (X : Matrix D D ℂ) (d : D) (j : D × Fin t) :
    (X * spread t D) d j = X d j.1 * (Real.sqrt t : ℂ)⁻¹ := by
  simp [Matrix.mul_apply,spread,mul_ite]

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
