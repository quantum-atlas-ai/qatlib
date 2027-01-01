/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Forms
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# An expansion invariant for the integer certificate

The same finite family of terms accounts for the absolute coefficient
budget, the packed integer and the real value. The family is only a
proof witness, so it need not be enumerated by the checker.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

open Finset

variable {d : Degree}

/-- A finite list of signed monomials simultaneously represents all three
evaluations of the expression. The indexing type can retain repetitions. -/
def Represents (p : Coordinates) (b : ℕ) (f : Form d) : Prop :=
  ∃ T : Type, ∃ (_ : Fintype T) (c : T → ℤ) (i : T → Degree),
    (∀ j, Within (i j) d) ∧
    f.mass = ∑ j, |c j| ∧
    f.packed b = ∑ j, c j * (b : ℤ) ^ slot (i j) ∧
    f.value p = ∑ j, (c j : ℝ) * mono p d (i j)

private theorem singleton (p : Coordinates) (b : ℕ) (f : Form d) (c : ℤ) (i : Degree)
    (hi : Within i d) (hm : f.mass = |c|) (hb : f.packed b = c * (b : ℤ)^slot i)
    (hp : f.value p = c * mono p d i) : Represents p b f := by
  refine ⟨Unit,inferInstance,fun _ => c,fun _ => i,fun _ => hi,?_,?_,?_⟩ <;> simp [hm,hb,hp]

private theorem sum_terms {p : Coordinates} {b : ℕ} {f g : Form d}
    (hf : Represents p b f) (hg : Represents p b g) : Represents p b (.add f g) := by
  obtain ⟨T,it,c,i,hi,hm,hb,hp⟩ := hf
  obtain ⟨S,instS,e,j,hj,hn,hb',hp'⟩ := hg
  refine ⟨T ⊕ S,inferInstance,Sum.elim c e,Sum.elim i j,?_,?_,?_,?_⟩
  · rintro (k|k)
    · exact hi k
    · exact hj k
  · simp [Form.mass,hm,hn,Fintype.sum_sum_type]
  · simp [Form.packed,hb,hb',Fintype.sum_sum_type]
  · simp [Form.value,hp,hp',Fintype.sum_sum_type]

private theorem product_terms {p : Coordinates} {b : ℕ} {e : Degree} {f : Form d} {g : Form e}
    (hf : Represents p b f) (hg : Represents p b g) : Represents p b (.mul f g) := by
  obtain ⟨T,it,c,i,hi,hm,hb,hp⟩ := hf
  obtain ⟨S,instS,x,j,hj,hn,hb',hp'⟩ := hg
  refine ⟨T × S,inferInstance,fun z => c z.1 * x z.2,fun z => combine (i z.1) (j z.2),
    fun z => within_combine (hi z.1) (hj z.2),?_,?_,?_⟩
  · simp only [Form.mass,hm,hn,Fintype.sum_prod_type,abs_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  · simp only [Form.packed,hb,hb',Fintype.sum_prod_type,slot_combine,pow_add]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  · simp only [Form.value,hp,hp',Fintype.sum_prod_type,Int.cast_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [mono_combine p (hi k) (hj l)]
    ring

/-- Every typed expression has a simultaneous expansion. -/
theorem represent (p : Coordinates) (b : ℕ) (f : Form d) : Represents p b f := by
  induction f with
  | lit z =>
    exact singleton p b _ z zeroDeg (by simp [Within]) rfl
      (by simp [Form.packed,slot,zeroDeg]) (by simp [Form.value,mono,zeroDeg])
  | low j =>
    exact singleton p b _ 1 zeroDeg (by simp [Within,zeroDeg])
      (by simp [Form.mass]) (by simp [Form.packed,slot,zeroDeg]) (by simp [Form.value])
  | high j =>
    exact singleton p b _ 1 j (by simp [Within])
      (by simp [Form.mass]) (by simp [Form.packed]) (by simp [Form.value])
  | add _ _ ih jh => exact sum_terms ih jh
  | mul _ _ ih jh => exact product_terms ih jh

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
