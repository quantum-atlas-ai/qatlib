/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Restrictions
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Removing the matched tail of a triangular column

After a column's cutoff all pairs coincide, so one application of
the squared mixer preserves the uniform terminal law. At the cutoff
the second marked spin changes this law to the signed terminal vector
that is also used in the center row.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

namespace Chain

private theorem mix_total (a : ℝ) (x : Bool) :
    ∑ y : Site, mix a (x,x) y * terminal (fun _ => 1) y = 1/2 := by
  cases x <;> apply Complex.ext <;>
    simp [mix,q,terminal,Fintype.sum_prod_type, -Complex.ofReal_sin,-Complex.ofReal_cos,Complex.mul_re,Complex.mul_im] <;>
    linear_combination (1/2:ℝ) * Real.sin_sq_add_cos_sq a

/-- If the last pair is forced to agree, its field on the prefix is
trivial. The diagonal single-site factor supplies the new terminal sign. -/
theorem strip (L : Chain) (t : ℕ) (f : Bool → ℂ)
    (h : ∀ x : Site, L.single t x = if x.1 = x.2 then f x.1 else 0) :
    L.sum (t+1) (terminal fun _ => 1) = L.sum t (terminal f) := by
  rw [sum_succ,sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize x (Fin.last t) = y
  obtain ⟨a,b⟩ := y
  by_cases he : a = b
  · subst b
    rw [next,mix_total,h]
    simp [terminal,links,key,edge,mul_comm]
  · simp [next,h,terminal,he]

/-- A length-t sum needs only its first t local fields. -/
theorem localize_same (L : Chain) (w : ℕ → Site → ℂ) (t : ℕ)
    (B : Site → ℂ) (h : ∀ i, i < t → ∀ x, w i x = 1) :
    (L.localize w).sum t B = L.sum t B := by
  rw [sum,sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [path_localize,Finset.prod_eq_one,mul_one]
  exact fun i _ => h _ i.isLt _

end Chain

namespace Input

variable {p : ℕ} (P : Input) {r s : Fin p}

private theorem remove (h : r < s) {u : ℕ} (hs : s.val < u) :
    (((P.chain.mark r).mark s).align s).sum u (terminal fun _ => 1) =
       (P.chain.mark r).sum s (terminal spin) := by
  induction u with
  | zero => omega
  | succ t ih =>
    by_cases he : t = s.val
    · subst t
      rw [Chain.strip _ _ spin]
      · unfold Chain.align
        rw [Chain.localize_same]
        · unfold Chain.mark
          rw [Chain.localize_same]
          intro i hi x
          exact ite_eq_right hi.ne
        · exact fun i hi _ => ite_eq_right (fun hn => (not_le.mpr hi) hn.1)
      · rintro ⟨a,b⟩
        by_cases hab : a = b
        · subst b
          simp [Chain.align,Chain.mark,Chain.localize,single_equal,show s.val ≠ r.val by omega]
        · simp [Chain.align,Chain.mark,Chain.localize,hab]
    · have ht : s.val < t := by omega
      rw [Chain.strip _ _ (fun _ => 1) _, ih ht]
      rintro ⟨a,b⟩
      by_cases hab : a = b
      · subst b
        simp [Chain.align,Chain.mark,Chain.localize,single_equal,he,
          show t ≠ r.val by omega]
      · simp [Chain.align,Chain.mark,Chain.localize,hab,ht.le]

/-- Every strictly upper entry is the same kind of marked contraction
as the final center row, using a shorter prefix of the input. -/
theorem column {β γ : Fin p → ℝ}
    (h : P.agreesWith β γ (upper (G β γ p))) (hrs : r < s) :
    (P.chain.mark r).sum s (terminal spin) = G β γ p (left r) (left s) :=
  (P.remove hrs s.isLt).symm.trans (triangular_sum h hrs)

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
