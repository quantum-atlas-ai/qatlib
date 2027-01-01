/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Table
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Priority
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# A deterministic optimum of the physical graph circuit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization MvPolynomial Set
variable {K : Type} [Fintype K] {p : ℕ}

/-- A physical code wins when it maximizes the actual polynomial
objective and breaks all ties in a fixed order. -/
def Wins (P : K → MvPolynomial (Coord p) ℚ) (w : K → ℝ)
    (x : Coord p → ℝ) : Prop :=
  Admissible x ∧ ∀ y, Cube y → Admissible y →
    total P w y ≤ total P w x ∧
      (total P w y = total P w x → Priority (order (Coord p)) x y)

/-- Feasibility implies the explicit cube bounds. -/
theorem cube_of_allowed {x : Coord p → ℝ} (hx : Admissible x) : Cube x := by
  obtain ⟨a,_,rfl⟩ := physical_iff.mp hx
  exact encode_cube a

/-- The image of the original control box is compact. -/
theorem compact_allowed (p : ℕ) :
    IsCompact {x : Coord p → ℝ | Admissible x} := by
  have he : {x : Coord p → ℝ | Admissible x} = encode '' box p :=
    Set.ext fun _ => physical_iff
  have hc : Continuous (encode (p := p)) := by
    apply continuous_pi
    rintro ⟨b,c,i⟩
    cases b <;> cases c <;> simp only [encode,turn,Bool.false_eq_true,↓reduceIte] <;>
      fun_prop
  rw [he]
  exact isCompact_Icc.image hc

/-- Weighted evaluation is continuous in the phase coordinates,
with no requirement on the signs of the weights. -/
theorem total_continuous (P : K → MvPolynomial (Coord p) ℚ) (w : K → ℝ) :
    Continuous (total P w) := by
  have hc (k : K) : Continuous (fun x : Coord p → ℝ => aeval x (P k)) := by
    change Continuous (fun x => eval₂ (algebraMap ℚ ℝ) x (P k))
    simp only [eval₂_eq_eval_map]
    exact continuous_eval _
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hc k)

/-- Global maximizers exist for every specialization, and even a
constant objective has a unique preferred code. -/
theorem winner_unique (P : K → MvPolynomial (Coord p) ℚ) (w : K → ℝ) :
    ∃! x, Wins P w x := by
  have hc := total_continuous P w
  obtain ⟨z,hz,hm⟩ := (compact_allowed p).exists_isMaxOn
    ⟨_,encode_allowed zero_in_box⟩ hc.continuousOn
  have hh : IsCompact ({x | Admissible x} ∩ {x | total P w x = total P w z}) :=
    (compact_allowed p).inter_right (isClosed_eq hc continuous_const)
  obtain ⟨x,⟨hx,he⟩,ht⟩ := priority_exists (order (Coord p)) hh ⟨z,hz,rfl⟩
  change total P w x = total P w z at he
  have hw : Wins P w x := by
    refine ⟨hx,fun y _ hy => ⟨(hm hy).trans_eq he.symm,fun hy' =>
      ht y ⟨hy,hy'.trans he⟩⟩⟩
  refine ⟨x,hw,fun y hy => ?_⟩
  have left := hy.2 x (cube_of_allowed hx) hx
  have right := hw.2 y (cube_of_allowed hy.1) hy.1
  have e := le_antisymm left.1 right.1
  exact order_antisymm (left.2 e) (right.2 e.symm)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ j, G.degree j ≤ D+1)

/-- A winning algebraic code decodes to an actual optimum of Eq. (8).
No isolated-maximum assumption or phase-grid approximation is used. -/
theorem winner_value [Fintype (Kind (2 * widthSum D p))] {x : Coord p → ℝ}
    (h : Wins (catalogue p (2 * widthSum D p)) (fun k => occurrences hd p k) x) :
    decode x ∈ box p ∧
      (instanceOf G).mean (decode x).1 (decode x).2 = maximum (instanceOf G) p := by
  refine ⟨decode_box h.1,le_antisymm (le_maximum _ (decode_box h.1)) ?_⟩
  obtain ⟨a,ha,he⟩ := (maximum_attained (instanceOf G) p).1
  have hv := (h.2 (encode a) (encode_cube a) (encode_allowed ha)).1
  rw [total_eq hd,decode_value hd h.1,he] at hv
  exact hv

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
