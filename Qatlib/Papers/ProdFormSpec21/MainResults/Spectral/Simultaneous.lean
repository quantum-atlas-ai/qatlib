/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ParallelGroups
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponentiating disjoint groups without changing their written order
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


/-- Reordering the summands preserves the support assumptions. -/
theorem Supported.perm (h : Supported op sites us) (hp : vs.Perm us) :
    Supported op sites vs := h.restrict (fun _ hv => hp.mem_iff.mp hv)

/-- Acting on disjoint sites makes an entire group's exponential
the product of the individual local gates, in the listed order. -/
theorem disjoint_exponential (hs : Supported op sites us)
    (hd : us.Pairwise (fun a b => Disjoint (sites a) (sites b))) (δ : ℝ) :
    HamiltonianEvolution (us.map op).sum δ = productStep δ (us.map op) := by
  induction us with
  | nil => simp [productStep,HamiltonianEvolution]
  | cons a us ih =>
    obtain ⟨ha,hu⟩ := List.pairwise_cons.mp hd
    have hc : Commute (op a) (us.map op).sum := by
      apply Commute.list_sum_right
      intro G hg
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
      exact hs.2 a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (ha b hb)
    have ht : Supported op sites us := hs.restrict (fun _ hb => List.mem_cons_of_mem _ hb)
    rw [List.map_cons,List.sum_cons]
    change _ = HamiltonianEvolution (op a) δ * productStep δ (us.map op)
    rw [← ih ht hu]
    unfold HamiltonianEvolution
    rw [smul_add,Matrix.exp_add_of_commute]
    exact (hc.smul_left _).smul_right _

/-- Taking a layer product over groups is the same as the
product over all labels in the resulting flattened order.
This identity does not reorder noncommuting terms. -/
theorem grouped_exponential (hs : Supported op sites gs.flatten)
    (hd : DisjointGroups sites W₀ gs) (δ : ℝ) :
    productStep δ (labelledLayers op gs) = productStep δ (gs.flatten.map op) := by
  induction gs with
  | nil => rfl
  | cons us gs ih =>
    rw [List.flatten_cons] at hs
    have hu : Supported op sites us := hs.restrict fun _ h => List.mem_append.mpr (.inl h)
    have hv : Supported op sites gs.flatten := hs.restrict fun _ h => List.mem_append.mpr (.inr h)
    have hh := ih hv (fun _ h => hd _ (List.mem_cons_of_mem _ h))
    rw [labelled_cons,List.flatten_cons,List.map_append]
    change HamiltonianEvolution (us.map op).sum δ * productStep δ (labelledLayers op gs) = _
    rw [hh,disjoint_exponential hu (hd _ List.mem_cons_self).2]
    simp only [productStep,List.map_append,List.prod_append]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
