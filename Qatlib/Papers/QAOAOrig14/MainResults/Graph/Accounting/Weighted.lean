/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Shape

@[expose] public section

/-!
# Weighted evaluation at fixed depth and degree

The runtime of the local arithmetic after classification is independent
of the ambient graph size. The inputs include the multiplicities, whose
magnitudes and construction still depend on the input graph.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

variable (β γ : Fin p → ℝ)

private theorem edge_budget (E : Finset (Sym2 (Fin n))) : E.card ≤ n*n := by
  let f : Fin n × Fin n → Sym2 (Fin n) := fun z => s(z.1,z.2)
  have h : Function.Surjective f := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j => exact ⟨(i,j),rfl⟩
  exact (Finset.card_le_univ E).trans
    ((Fintype.card_le_of_surjective f h).trans_eq (by simp))

private theorem local_bound (E : Finset (Sym2 (Fin n))) (hn : n ≤ q) :
    localCost n E.card p ≤ localCost q (q*q) p := by
  have he := (edge_budget E).trans (Nat.mul_le_mul hn hn)
  unfold localCost
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hn) ?_
  gcongr

/-- Evaluate a marked type using a fixed representative. -/
def byKind (g : Kind q) :=
  localProgram g.out.2.1 g.out.2.2 β γ

/-- The output is independent of the chosen numbering and the work is
uniformly bounded by the width and depth alone. -/
theorem byKind_spec (g : Kind q) :
    (byKind β γ g).1.re = evalKind β γ g ∧
      (byKind β γ g).2 ≤ localCost q (q*q) p := by
  rw [byKind,localProgram_spec]
  exact ⟨congrArg (evalKind β γ) (Quotient.out_eq g),local_bound _ (Nat.le_of_lt_succ g.out.1.isLt)⟩

/-- Evaluate only represented types, then multiply by their weights and sum.
Each conversion and scalar multiplication uses one cell. -/
def weighted (S : Finset (Kind q)) (w : Kind q → ℕ) :=
  scan S fun g =>
    let y := byKind β γ g
    ((w g : ℂ) * y.1,y.2+2)

/-- The counted program realizes the weighted real sum without approximation. -/
theorem weighted_value (S : Finset (Kind q)) (w : Kind q → ℕ) :
    (weighted β γ S w).1.re = ∑ g ∈ S, (w g : ℝ) * evalKind β γ g := by
  rw [weighted,scan_spec]
  simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun g _ => congrArg ((w g : ℝ) * ·) (byKind_spec β γ g).1

/-- An angle-independent bound on the number of scalar operations. -/
def tableCost (q p : ℕ) := Nat.card (Kind q) * (localCost q (q*q) p + 3)

/-- The postprocessing cost counts one invocation per type, with
arbitrary weights, including zero. -/
theorem weighted_bound (S : Finset (Kind q)) (w : Kind q → ℕ) :
    (weighted β γ S w).2 ≤ tableCost q p := by
  let _ := Fintype.ofFinite (Kind q)
  have h : S.card ≤ Nat.card (Kind q) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  unfold weighted
  refine (scan_bound _ _ (d := localCost q (q*q) p + 2) ?_).trans
    (Nat.mul_le_mul_right _ h)
  exact fun g _ => Nat.add_le_add_right (byKind_spec β γ g).2 2

/-- Equations (24) and (25) as a joint correctness and work theorem.
The table calculation after counting weights depends only on D and p. -/
theorem evaluate {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ i, G.degree i ≤ D+1) :
    let out := weighted β γ (occurring hd p) (occurrences hd p)
    out.1.re = (instanceOf G).mean β γ ∧ out.2 ≤ tableCost (2 * widthSum D p) p := by
  dsimp only
  rw [weighted_value,equation25 hd]
  exact ⟨rfl,weighted_bound β γ _ _⟩

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
