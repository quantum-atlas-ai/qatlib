/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.OverlapCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Disjoint simultaneous gate groups of bounded width
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}


/-- Every group fits into w distinct control slots and has
pairwise disjoint data supports. Empty groups are allowed. -/
def DisjointGroups (sites : τ → Finset (Fin N)) (w : ℕ) (gs : List (List τ)) :=
  ∀ us ∈ gs, us.length ≤ w ∧ us.Pairwise (fun a b => Disjoint (sites a) (sites b))

/-- If each group is full or contains an overlapping term, its
total capacity is bounded by one charge for each used slot and
a full group charge for each overlap. -/
theorem capacity (h : ∀ us ∈ gs, us.length < W₀ → overlapCount sites a₀ us ≠ 0) :
    gs.length * W₀ ≤ gs.flatten.length + overlapCount sites a₀ gs.flatten * W₀ := by
  induction gs with
  | nil => simp
  | cons us gs ih =>
    have hh := ih (fun vs hv => h vs (List.mem_cons_of_mem _ hv))
    have hx : W₀ ≤ us.length + overlapCount sites a₀ us * W₀ := by
      by_cases hu : us.length < W₀
      · have hl : 1 ≤ overlapCount sites a₀ us := Nat.one_le_iff_ne_zero.mpr
          (h us List.mem_cons_self hu)
        have hw := Nat.mul_le_mul_right W₀ hl
        omega
      omega
    rw [List.length_cons,List.flatten_cons,List.length_append,overlap_append,
      add_mul,one_mul,add_mul]
    omega

/-- A strict spare-capacity inequality produces one admissible
group for the next labelled term. -/
theorem free_group (h : gs.flatten.length + overlapCount sites a₀ gs.flatten * W₀ <
    gs.length * W₀) : ∃ us ∈ gs, us.length < W₀ ∧
      ∀ b ∈ us, Disjoint (sites a₀) (sites b) := by
  by_contra hn
  exact h.not_ge (capacity (fun us hu hw hz => hn ⟨us,hu,hw,overlap_zero.mp hz⟩))

/-- Insert the next term into a free group without changing
the number of available rounds or losing any term. -/
theorem insert_group (hg : DisjointGroups sites W₀ gs)
    (h : gs.flatten.length + overlapCount sites a₀ gs.flatten * W₀ < gs.length * W₀) :
    ∃ ys, DisjointGroups sites W₀ ys ∧ ys.length = gs.length ∧
      ys.flatten.Perm (a₀::gs.flatten) := by
  obtain ⟨us,hu,hw,ha⟩ := free_group h
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hu
  refine ⟨p++(a₀::us)::q,?_,by simp,?_⟩
  · intro vs hv
    rcases List.mem_append.mp hv with h₁ | h₂
    · exact hg _ (List.mem_append.mpr (.inl h₁))
    rcases List.mem_cons.mp h₂ with rfl | h₃
    · have hs := hg us (List.mem_append.mpr (.inr List.mem_cons_self))
      exact ⟨by simpa using hw,List.pairwise_cons.mpr ⟨ha,hs.2⟩⟩
    exact hg _ (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h₃)))
  simp only [List.flatten_append,List.flatten_cons,List.cons_append]
  exact List.perm_middle

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
