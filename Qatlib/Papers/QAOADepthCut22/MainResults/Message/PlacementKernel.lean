/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Reflections
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The triangular exponent for placement

Separate the four sign choices of the two noncentral indices in
Eq. (A.32). The symmetries reduce their contribution to the two
terms of Eq. (A.33).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


/-- Spin associated to a computational basis bit. -/
def spin (b : Bool) : ℂ := if b then -1 else 1

theorem zz_factor (x y : Bool) : zz x y = spin x * spin y := by
  cases x <;> cases y <;> simp [spin,zz,sgn]

theorem zz_comm (x y : Bool) : zz x y = zz y x := by rw [zz,sgn_symm];rfl

/-- The diagonal part of the exponent, before negation. -/
def diagonal (γ : Fin p → ℝ) (a : Bits p) (s : Fin p) : ℂ :=
  (γ s : ℂ)^2 * (1 - zz (a (left s)) (a (right s)))

/-- Off-diagonal summand from the positive triangular region alone. -/
def coupling (γ : Fin p → ℝ) (a : Bits p) (M : Fin p → Fin p → ℂ) (r s : Fin p) : ℂ :=
  (γ r : ℂ) * (γ s : ℂ) * (M r s * spin (a (left r)) -
    star (M r s) * spin (a (right r))) * (spin (a (left s)) - spin (a (right s)))

/-- Keep only the positive-index triangular data. -/
def upper (M : Pos p → Pos p → ℂ) (r s : Fin p) := M (left r) (left s)

variable (β γ : Fin p → ℝ) (m : ℕ) (a : Bits p)

private def term (j k : Pos p) :=
  G β γ m j k * (Gamma γ j:ℂ) * (Gamma γ k:ℂ) * zz (a j) (a k)

private def four (r s : Fin p) :=
  (term β γ m a (left r) (left s) + term β γ m a (left r) (right s)) +
  (term β γ m a (right r) (left s) + term β γ m a (right r) (right s))

private theorem zero_first (j : Pos p) : term β γ m a (middle p) j = 0 := by
  simp [term,center_angle]

private theorem zero_last (j : Pos p) : term β γ m a j (middle p) = 0 := by
  simp [term,center_angle]

private theorem term_comm (j k : Pos p) :
    term β γ m a j k = term β γ m a k j := by
  rw [term,term,G_comm β γ m j k,zz_comm (a j) (a k)]
  ring

private theorem four_comm (r s : Fin p) : four β γ m a r s = four β γ m a s r := by
  rw [four,four,term_comm β γ m a (left r) (left s),term_comm β γ m a (left r) (right s),
    term_comm β γ m a (right r) (left s),term_comm β γ m a (right r) (right s)]
  ring

private theorem four_sum :
    energy γ (G β γ m) a = ∑ r, ∑ s, four β γ m a r s := by
  change ∑ j, ∑ k, term β γ m a j k = _
  rw [sum_sites]
  simp only [zero_first,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_sites,sum_sites (fun k => term β γ m a (right r) k)]
  simp only [zero_last,zero_add,four,Finset.sum_add_distrib]

private theorem four_diag (s : Fin p) :
    four β γ m a s s = 2 * diagonal γ a s := by
  simp only [four,term,diagonal,(angles γ s).1,(angles γ s).2,Complex.ofReal_neg,
    G_diagonal,G_comm β γ m (right s) (left s),G_opposite,zz_same,
    zz_comm (a (right s)) (a (left s))]
  ring

private theorem four_pair {r s : Fin p} (h : r < s) :
    four β γ m a r s = coupling γ a (upper (G β γ m)) r s := by
  obtain ⟨h₁,h₂,h₃⟩ := triangular β γ m h
  simp only [four,term, (angles γ r).1,(angles γ r).2,(angles γ s).1,(angles γ s).2,
    Complex.ofReal_neg,coupling,upper,zz_factor,← h₁, ← star_eq_iff_star_eq.mp h₂.symm,
    ← star_eq_iff_star_eq.mp h₃.symm]
  ring


private theorem separate (f : Fin p → Fin p → ℂ) (hf : ∀ r s, f r s = f s r) :
    ∑ r, ∑ s, f r s = ∑ r, f r r + 2 * ∑ s, ∑ r with r < s, f r s := by
  let h (r s : Fin p) := if r < s then f r s else 0
  have he (r s : Fin p) : f r s = (if r = s then f r r else 0) + (h r s + h s r) := by
    rcases lt_trichotomy r s with hrs|hrs|hrs
    · simp [h,hrs,hrs.ne,hrs.not_gt]
    · subst s
      simp [h]
    · simp [h,hrs,hrs.ne',hrs.not_gt,hf r s]
  have eq : ∑ r, ∑ s, f r s =
      ∑ r, ∑ s, ((if r = s then f r r else 0) + (h r s + h s r)) := by
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => he r s
  rw [eq]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm (f := h),two_mul]
  simp only [Finset.sum_filter,h]

/-- Triangular exponent computed from one independent half of the matrix. -/
def exponent (γ : Fin p → ℝ) (a : Bits p) (M : Fin p → Fin p → ℂ) :=
  -(∑ s, diagonal γ a s) - ∑ s, ∑ r with r < s, coupling γ a M r s

/-- Eq. (A.33), including the symmetry factor for the cross terms. -/
theorem reduced_exponent :
    -(1/2:ℂ) * energy γ (G β γ m) a = exponent γ a (upper (G β γ m)) := by
  rw [four_sum,separate _ (four_comm β γ m a)]
  have he : (∑ s, ∑ r with r < s, four β γ m a r s) =
      ∑ s, ∑ r with r < s, coupling γ a (upper (G β γ m)) r s := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r hr => ?_
    exact four_pair β γ m a (Finset.mem_filter.mp hr).2
  simp only [he, four_diag, ← Finset.mul_sum,exponent]
  ring

theorem triangular_message :
    H β γ (m+1) a = Complex.exp (exponent γ a (upper (G β γ m))) := by
  rw [H_matrix,reduced_exponent]

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
