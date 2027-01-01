/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Simultaneous
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact local refinement of an existing commuting layer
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


/-- Every pair of terms in the given layer commutes. Terms in
different layers may fail to commute. -/
def CommutingTerms (op : τ → Matrix (Fin D) (Fin D) ℂ) (us : List τ) :=
  ∀ a ∈ us, ∀ b ∈ us, Commute (op a) (op b)

/-- A product of exponentials of commuting terms gives exactly
the exponential of the layer sum, including repeated terms. -/
theorem commuting_exponential (h : CommutingTerms op us) (δ : ℝ) :
    productStep δ (us.map op) = HamiltonianEvolution (us.map op).sum δ := by
  induction us with
  | nil => simp [productStep,HamiltonianEvolution]
  | cons a us ih =>
    have hu : CommutingTerms op us :=
      fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hc : Commute (op a) (us.map op).sum := by
      apply Commute.list_sum_right
      intro G hg
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
      exact h a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons,List.sum_cons]
    change HamiltonianEvolution (op a) δ * productStep δ (us.map op) = _
    rw [ih hu]
    unfold HamiltonianEvolution
    rw [smul_add,Matrix.exp_add_of_commute]
    exact (hc.smul_left _).smul_right _

/-- Allocate enough disjoint rounds inside one commuting layer.
The number of rounds times the available width is at most the
number of terms plus one width charge per overlap and one for
rounding. The original layer exponential is preserved for all δ. -/
theorem refine_layer (hw : 0 < W₀) (hs : Supported op sites us)
    (ho : ∀ a ∈ us, overlapCount sites a us ≤ r₀) (hc : CommutingTerms op us) :
    ∃ gs, DisjointGroups sites W₀ gs ∧ gs.flatten.Perm us ∧
      gs.length*W₀ ≤ us.length + (r₀+1)*W₀ ∧
      ∀ δ, productStep δ (labelledLayers op gs) = HamiltonianEvolution (us.map op).sum δ := by
  let q := us.length / W₀
  have hl : us.length + r₀*W₀ ≤ (q+(r₀+1))*W₀ := by
    have h : us.length < q*W₀+W₀ := Nat.lt_div_mul_add hw
    rw [add_mul,add_mul,one_mul]
    omega
  obtain ⟨gs,hg,hm,hp⟩ := partition_terms hl ho
  refine ⟨gs,hg,hp,?_,?_⟩
  · rw [hm,add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  intro δ
  have hc' : CommutingTerms op gs.flatten :=
    fun a ha b hb => hc a (hp.mem_iff.mp ha) b (hp.mem_iff.mp hb)
  rw [grouped_exponential (hs.perm hp) hg,commuting_exponential hc',(hp.map op).sum_eq]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
