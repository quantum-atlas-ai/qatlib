/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.IncidenceCount
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DisjointGroups
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A square-root width assignment for local controlled terms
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


/-- Allocate m rounds of width w. The capacity condition reserves
one full round per possible overlap and one slot per term. -/
theorem partition_terms (hn : us.length + r₀*W₀ ≤ m*W₀)
    (ho : ∀ a ∈ us, overlapCount sites a us ≤ r₀) :
    ∃ gs, DisjointGroups sites W₀ gs ∧ gs.length = m ∧ gs.flatten.Perm us := by
  induction us with
  | nil =>
    refine ⟨List.replicate m [],?_,List.length_replicate,?_⟩
    · intro vs hv
      have he := (List.mem_replicate.mp hv).2
      simp [he]
    simp
  | cons a us ih =>
    rw [List.length_cons] at hn
    have ht (b : τ) (hb : b ∈ us) : overlapCount sites b us ≤ r₀ := by
      have hh := ho b (List.mem_cons_of_mem _ hb)
      rw [overlapCount] at hh
      omega
    obtain ⟨gs,hg,hm,hp⟩ := ih (by omega) ht
    have ha := ho a List.mem_cons_self
    rw [overlapCount] at ha
    have hx : overlapCount sites a us ≤ r₀ := by omega
    have hu : gs.flatten.length + overlapCount sites a gs.flatten * W₀ < gs.length * W₀ := by
      rw [hm,hp.length_eq,overlap_perm _ _ hp]
      have := Nat.mul_le_mul_right W₀ hx
      omega
    obtain ⟨ys,hy,hl,hz⟩ := insert_group hg hu
    exact ⟨ys,hy,hl.trans hm,hz.trans (hp.cons a)⟩

/-- Number of flag copies available to control a disjoint group. -/
def slotCount (N : ℕ) := N.sqrt+1

/-- The available control width covers the square root of the
site count and uses at most twice that square root. -/
theorem slot_range (hn : 0 < N) :
    N ≤ slotCount N * slotCount N ∧ (slotCount N:ℝ) ≤ 2*Real.sqrt N := by
  have h₁ : (N.sqrt:ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' N
  have h₂ : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  refine ⟨(Nat.lt_succ_sqrt N).le,?_⟩
  rw [slotCount,Nat.cast_add,Nat.cast_one]
  linarith only [h₁,h₂]

/-- For N sites, arity k and at most d terms per site, one
first-order pass can be arranged in kd+dw rounds with the
integer width chosen here as floor(√N)+1. The grouping may
reorder the terms of the original sum. -/
theorem parallel_partition (hn : 0 < N)
    (hs : ∀ a ∈ us, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀) :
    ∃ gs, DisjointGroups sites (slotCount N) gs ∧
      gs.length = k*c₀ + c₀*slotCount N ∧ gs.flatten.Perm us := by
  apply partition_terms (r₀ := k*c₀)
  · have hl := incidence_length (fun a ha => (hs a ha).1) hd
    have hw := Nat.mul_le_mul_left c₀ (slot_range hn).1
    rw [add_mul,mul_assoc c₀]
    omega
  exact fun a ha => overlap_bound (hs a ha).2 hd

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
