/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Depth and serial pulse count for one rescheduled step

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- Reversing the order of rows does not change the number of pulses. -/
theorem reverse_count (gs : List (List τ)) :
    gs.reverse.flatten.length = gs.flatten.length := by
  induction gs with
  | nil => rfl
  | cons us gs ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append, ih]
    omega

/-- There are two pulses per original term and four per retained pair. -/
theorem program_count (hs : List (List τ)) (bs : List (List (τ × τ))) :
    (program hs bs).flatten.length = 2*hs.flatten.length + 4*bs.flatten.length := by
  have ht : (halfPass hs).flatten.length = hs.flatten.length := by
    induction hs with
    | nil => rfl
    | cons us hs ih =>
      change (taps id (1/2) us ++ (halfPass hs).flatten).length = _
      rw [List.length_append, List.flatten_cons, List.length_append, ih, taps, List.length_map]
  have hp : (bs.flatMap block).flatten.length = 4*bs.flatten.length := by
    induction bs with
    | nil => simp
    | cons ps bs ih =>
      rw [List.flatMap_cons, List.flatten_append, List.length_append, ih]
      simp only [block, List.flatten_cons, List.flatten_nil, List.length_append,
        List.length_nil, taps, List.length_map]
      omega
  rw [program, List.flatten_append, List.length_append, hp, mirror, List.flatten_append,
    List.length_append, reverse_count, ht]
  omega

/-- The arity and incidence constant multiplying the square root in the row count. -/
def rowFactor (k d : ℕ) : ℝ :=
  2*((k:ℝ)+2)*d + 4*((↑(2*k):ℝ)+2)*(↑(k*d*d))

/-- The number of physical rows is bounded using the two independent colorings. -/
theorem row_count
    (hh : (hs.length:ℝ) ≤ ((k:ℝ)+2)*d*Real.sqrt N)
    (hb : (bs.length:ℝ) ≤ ((↑(2*k):ℝ)+2)*(↑(k*d*d))*Real.sqrt N) :
    ((program hs bs).length:ℝ) ≤ rowFactor k d * Real.sqrt N := by
  rw [program_length, rowFactor]
  push_cast at hb ⊢
  linarith only [hh, hb]

/-- The serial cost stays linear in the number of sites even for a prescribed order. -/
theorem serial_count
    (ha : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d)
    (ht : hs.flatten.Perm gs.flatten) (hp : bs.flatten.Perm (edges sites gs)) :
    (program hs bs).flatten.length ≤ (2*d + 4*(k*d*d))*N := by
  have he (z : τ × τ) (hz : z ∈ edges sites gs) : (footprint sites z).Nonempty := by
    obtain ⟨j, hj⟩ := (ha _ (endpoints hz).1).1
    exact ⟨j, Finset.mem_union.mpr (.inl hj)⟩
  have h₁ := incidence_length (fun a hx => (ha a hx).1) hd
  have h₂ := incidence_length he (pair_incidence (fun a hx => (ha a hx).2) hd)
  rw [program_count, ht.length_eq, hp.length_eq, add_mul, mul_assoc 2, mul_assoc 4]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
