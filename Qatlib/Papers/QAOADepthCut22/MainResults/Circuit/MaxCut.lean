/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cone
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.RootPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the actual MaxCut circuit to the finite iteration

For every edge in a regular graph of girth greater than `2p+1`, the
full alternating circuit has the same edge moment. Its measured cut
fraction is the value of the finite iteration of arXiv:2110.14206v3,
Eqs. (2.4)–(2.6) and (3.1)–(3.8). The degree is `D+1`, so `D>0`
is required when dividing by the square root.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {p D : ℕ}
    (β γ : Fin p → ℝ)

/-- Actual mean of the product of the two output spins. -/
def edgeMean (D : ℕ) (E : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  ∑ x, probability β γ (scaledCost D E) x * parity x e

/-- Expected number of cut edges under the circuit's Born law. -/
def cutMean (D : ℕ) (E : Finset (Sym2 V)) : ℝ :=
  ∑ x, probability β γ (scaledCost D E) x * cut E x

theorem edgeMean_coe (D : ℕ) (E : Finset (Sym2 V)) (e : Sym2 V) :
    (edgeMean β γ D E e : ℂ) =
      expectation β γ (scaledCost D E) (fun x => (parity x e : ℂ)) := by
  rw [expectation_born,edgeMean,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

/-- The sum over edges is justified by normalization, independently
of graph regularity. -/
theorem cutMean_sum (D : ℕ) (E : Finset (Sym2 V)) :
    cutMean β γ D E = ∑ e ∈ E, (1 - edgeMean β γ D E e) / 2 := by
  unfold cutMean cut
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [← mul_div_assoc,mul_sub,mul_one,← Finset.sum_div,Finset.sum_sub_distrib,
    probability_total,edgeMean]

variable {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {u v : V}

/-- The two remaining paths after exact graph reduction and pruning,
Eq. (4.12). This identity also applies at depth zero. -/
theorem edge_formula (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) :
    (edgeMean β γ D G.edgeFinset s(u,v) : ℂ) = rootSum β γ D p := by
  rw [edgeMean_coe, restrict_edge D β γ a, tree_readout β γ hg hd a]

/-- The observable at every edge has the same value. -/
theorem uniform_edge (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeMean β γ D G.edgeFinset e = edgeMean β γ D G.edgeFinset s(u,v) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h : G.Adj x y := mem_edgeFinset.mp he
    exact Complex.ofReal_inj.mp ((edge_formula β γ hg hd h).trans (edge_formula β γ hg hd a).symm)

/-- Eq. (2.4), for any chosen edge. -/
theorem cut_of_edge (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) :
    cutMean β γ D G.edgeFinset =
      (G.edgeFinset.card : ℝ) * (1 - edgeMean β γ D G.edgeFinset s(u,v)) / 2 := by
  rw [cutMean_sum]
  have h := Finset.sum_congr (s₂ := G.edgeFinset) rfl fun e he =>
    congrArg (fun r : ℝ => (1-r)/2) (uniform_edge β γ hg hd a he)
  exact h.trans (by rw [Finset.sum_const,nsmul_eq_mul,mul_div_assoc])

/-- Eq. (2.5), with a nonzero denominator certified by the input edge. -/
theorem cut_fraction (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) :
    cutMean β γ D G.edgeFinset / G.edgeFinset.card =
      1/2 - edgeMean β γ D G.edgeFinset s(u,v) / 2 := by
  have hn : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u,v),mem_edgeFinset.mpr a⟩
  have hp : (G.edgeFinset.card : ℝ) ≠ 0 := by positivity
  rw [cut_of_edge β γ hg hd a]
  field_simp

/-- The normalization of `ν` in Eq. (2.6), with the original
prefactor of Eq. (3.8). -/
theorem edge_value (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) :
    nuPF β γ D = -(Real.sqrt D : ℂ) / 2 * (edgeMean β γ D G.edgeFinset s(u,v) : ℂ) := by
  rw [edge_formula β γ hg hd a,nuPF_root]

/-- Eq. (3.1) with the finite iteration computed by `nuPF`. -/
theorem finite_fraction (hD : 0 < D) (hg : LargeGirth G p)
    (hd : G.IsRegularOfDegree (D+1)) (a : G.Adj u v) :
    cutMean β γ D G.edgeFinset / G.edgeFinset.card =
      1/2 + (nuPF β γ D).re / Real.sqrt D := by
  have hp : Real.sqrt (D : ℝ) ≠ 0 := by positivity
  rw [cut_fraction β γ hg hd a,edge_value β γ hg hd a]
  rw [show -(Real.sqrt D : ℂ)/2 * (edgeMean β γ D G.edgeFinset s(u,v) : ℂ) =
      ((-(Real.sqrt D)/2 * edgeMean β γ D G.edgeFinset s(u,v) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  field_simp
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
