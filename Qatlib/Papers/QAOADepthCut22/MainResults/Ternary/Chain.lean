/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Placement
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Path sums with interactions through a three-valued difference

A site is a pair of spins. Its interactions with earlier sites see
only the difference of the two spins. Two aligned cases therefore share
one branch even though they have different mixer elements.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions

/-- The forward and backward computational-basis bits at one distance. -/
abbrev Site := Bool × Bool

/-- The three possible half-differences. The two unequal pairs retain
the forward bit. -/
def key (x : Site) : Option Bool := if x.1 = x.2 then none else some x.1

/-- Forward and backward edges joining one pair to the next. -/
def mix (b : ℝ) (x y : Site) : ℂ := q b x.1 y.1 * q (-b) y.2 x.2

/-- The mixer, one-site factor, and earlier-to-later interaction.
The last argument of the interaction is the later pair's forward bit
when its two coordinates differ. -/
structure Chain where
  /-- Mixing angles, ordered from the ends toward the center. -/
  angle : ℕ → ℝ
  /-- Local factors, including fields induced by already removed sites. -/
  single : ℕ → Site → ℂ
  /-- Interaction with a later unmatched pair. -/
  link : ℕ → ℕ → Site → Bool → ℂ

namespace Chain

variable (L : Chain) {t : ℕ}

/-- Equal spins at the later site produce a unit interaction. -/
def edge (r s : ℕ) (x : Site) : Option Bool → ℂ
  | none => 1
  | some b => L.link r s x b

/-- Weight of the first t sites, including the mixer leading from
site t−1 to the terminal pair numbered t. -/
def path (t : ℕ) (x : Fin (t+1) → Site) : ℂ :=
  ∏ i : Fin t, (L.single i (x i.castSucc) *
    mix (L.angle i) (x i.castSucc) (x i.succ) *
    ∏ j : Fin t, if j < i then
      L.edge j i (x j.castSucc) (key (x i.castSucc)) else 1)

/-- The contraction with a specified terminal vector. -/
def sum (t : ℕ) (B : Site → ℂ) : ℂ :=
  ∑ x : Fin (t+1) → Site, L.path t x * B (x (Fin.last t))

/-- Append a terminal pair. -/
def append (x : Fin t → Site) (y : Site) : Fin (t+1) → Site :=
  Fin.snoc (α := fun _ => Site) x y

theorem append_last (x : Fin t → Site) (y : Site) : append x y (Fin.last t) = y :=
  Fin.snoc_last (α := fun _ => Site) _ _

theorem append_old (x : Fin t → Site) (y : Site) (i : Fin t) :
    append x y i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => Site) _ _ _

/-- Expose the terminal pair as a separate summation variable. -/
theorem sum_append (f : (Fin (t+1) → Site) → ℂ) :
    ∑ x, f x = ∑ x : Fin t → Site, ∑ y, f (append x y) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (t+1) => Site)).sum_comp f,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Zero-length contraction. -/
theorem sum_zero (B : Site → ℂ) : L.sum 0 B = ∑ x, B x := by
  rw [sum,sum_append]
  simp only [path,append_last]
  simp

/-- The factors induced by one newly attached pair on the entire prefix. -/
def links (t : ℕ) (x : Fin (t+1) → Site) (d : Option Bool) : ℂ :=
  ∏ i : Fin t, L.edge i t (x i.castSucc) d

/-- Extending the chain modifies only the last mixer and its incident factors. -/
theorem path_append (x : Fin (t+1) → Site) (y : Site) :
    L.path (t+1) (append x y) =
      L.path t x * (L.single t (x (Fin.last t)) *
        mix (L.angle t) (x (Fin.last t)) y *
        L.links t x (key (x (Fin.last t)))) := by
  rw [path,Fin.prod_univ_castSucc,path]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_castSucc]
    have hi : ¬Fin.last t < i.castSucc := not_lt.mpr (Fin.castSucc_lt_last i).le
    simp only [← Fin.castSucc_succ,append_old,Fin.val_castSucc,hi,ite_false,mul_one,
      Fin.castSucc_lt_castSucc_iff]
  · rw [Fin.prod_univ_castSucc]
    simp only [ite_true, Fin.val_last,Fin.succ_last,append_last,
      append_old,Fin.castSucc_lt_last,Fin.val_castSucc,lt_self_iff_false,ite_false,mul_one]
    rfl

end Chain

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
