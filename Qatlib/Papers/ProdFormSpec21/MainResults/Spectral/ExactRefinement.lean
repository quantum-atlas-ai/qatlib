/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LayerRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Preserving every noncommuting boundary of the supplied first-order list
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


/-- Concatenating two blocks of rounds preserves their order
of multiplication. -/
theorem layered_append (op : τ → Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (gs ws : List (List τ)) :
    productStep δ (labelledLayers op (gs++ws)) =
      productStep δ (labelledLayers op gs) * productStep δ (labelledLayers op ws) := by
  simp only [labelledLayers,grouped,productStep,List.map_append,List.prod_append]

/-- Refinement preserves the exact physical step, including
the prescribed order of all originally noncommuting layers.
The round budget depends on the number of original layers
and the total term count. -/
theorem refine_layers (hw : 0 < W₀) (hs : Supported op sites gs.flatten)
    (ho : ∀ a ∈ gs.flatten, overlapCount sites a gs.flatten ≤ r₀)
    (hc : ∀ us ∈ gs, CommutingTerms op us) :
    ∃ ws, DisjointGroups sites W₀ ws ∧ ws.flatten.Perm gs.flatten ∧
      ws.length*W₀ ≤ gs.flatten.length + gs.length*((r₀+1)*W₀) ∧
      ∀ δ, productStep δ (labelledLayers op ws) = productStep δ (labelledLayers op gs) := by
  induction gs with
  | nil => exact ⟨[],by simp [DisjointGroups],List.Perm.refl _,by simp,fun _ => rfl⟩
  | cons us gs ih =>
    rw [List.flatten_cons] at hs ho
    have hu : ∀ a ∈ us, a ∈ us++gs.flatten := fun _ h => List.mem_append.mpr (.inl h)
    have hv : ∀ a ∈ gs.flatten, a ∈ us++gs.flatten := fun _ h => List.mem_append.mpr (.inr h)
    have hu' (a : τ) (h : a ∈ us) : overlapCount sites a us ≤ r₀ := by
      have hb := ho a (hu a h)
      rw [overlap_append] at hb
      omega
    have hv' (a : τ) (h : a ∈ gs.flatten) : overlapCount sites a gs.flatten ≤ r₀ := by
      have hb := ho a (hv a h)
      rw [overlap_append] at hb
      omega
    obtain ⟨p,hp,he,hq,ha⟩ := refine_layer hw (hs.restrict hu) hu' (hc us List.mem_cons_self)
    obtain ⟨r,hr,he',hq',ha'⟩ := ih (hs.restrict hv) hv' (fun xs h => hc xs (List.mem_cons_of_mem _ h))
    refine ⟨p++r,?_,?_,?_,?_⟩
    · exact fun xs h => (List.mem_append.mp h).elim (hp xs) (hr xs)
    · rw [List.flatten_append,List.flatten_cons]
      exact he.append he'
    · rw [List.length_append,List.flatten_cons,List.length_append,List.length_cons,
        add_mul,add_mul gs.length,one_mul]
      omega
    intro δ
    rw [layered_append,ha,ha',labelled_cons]
    rfl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
