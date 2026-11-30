/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.IsingPart03.MainResults.EndpointGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Two-color state sum of a checkerboard graph

In the setting of [Lidar2004], Section VI, each crossing gives an edge between its two
black regions. A smoothing specifies a subset of these edges. The spanning graph computes
the number of spin assignments compatible with the subset, including loops and isolated
black regions. The input from a planar diagram is the Euler relation for its smoothing
circle counts. The theorem derives the bracket–Potts identity from this relation and the
local crossing weights.
-/

open scoped BigOperators Classical
open Qatlib.Papers.IsingPart03.MainResults

namespace Qatlib.Papers.IsingPart03.MainResults

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The spanning graph of selected crossings on the black regions. Loops impose no color
constraint, and distinct parallel crossings contribute the same adjacency. -/
def selectedCrossingGraph (blackRegions : E → V × V) (selected : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ selected,
    blackRegions e = (u, v) ∨ blackRegions e = (v, u)
  symm := ⟨by
    rintro u v ⟨hne, e, he, hends⟩
    exact ⟨hne.symm, e, he, hends.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Number of connected components of the spanning graph of selected crossings. -/
noncomputable def selectedComponentCount (ends : E → V × V) (selected : Finset E) : ℕ :=
  Nat.card (selectedCrossingGraph ends selected).ConnectedComponent

/-- A coloring is compatible precisely when it agrees across each selected crossing. -/
def CompatibleColoring (ends : E → V × V) (selected : Finset E) (s : V → ZMod 2) : Prop :=
  ∀ e ∈ selected, s (ends e).1 = s (ends e).2

/-- Compatible colorings correspond to assignments of one bit to each connected component. -/
noncomputable def componentColoringEquiv (ends : E → V × V) (selected : Finset E) :
    {s : V → ZMod 2 // CompatibleColoring ends selected s} ≃
      ((selectedCrossingGraph ends selected).ConnectedComponent → ZMod 2) where
  toFun s := SimpleGraph.ConnectedComponent.lift s.val (by
    intro u v w
    suffices h : s.val u = s.val v from fun _ => h
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨_, e, he, hends⟩ := hadj
      have hc := s.property e he
      rcases hends with h | h <;> rw [h] at hc
      · exact hc.trans ih
      · exact hc.symm.trans ih)
  invFun f := ⟨fun x => f ((selectedCrossingGraph ends selected).connectedComponentMk x), by
    intro e he
    by_cases h : (ends e).1 = (ends e).2
    · rw [h]
    · exact congrArg f (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ⟨h, e, he, Or.inl (Prod.eta _)⟩))⟩
  left_inv s := Subtype.ext rfl
  right_inv f := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl

omit [Fintype E] [DecidableEq E] in
/-- The number of compatible spin assignments is two to the power of the component count. -/
private theorem compatible_coloring_count (ends : E → V × V) (selected : Finset E) :
    ((Finset.univ : Finset (V → ZMod 2)).filter (CompatibleColoring ends selected)).card =
      2 ^ selectedComponentCount ends selected := by
  classical
  let _ := Fintype.ofFinite (selectedCrossingGraph ends selected).ConnectedComponent
  have h := Fintype.card_congr (componentColoringEquiv ends selected)
  rw [Fintype.card_fun, ZMod.card] at h
  rw [selectedComponentCount, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_subtype] using h

/-- The product of the crossing coefficients selected by a smoothing and of the complementary
coefficients at the other crossings. -/
noncomputable def smoothingWeight (selected : Finset E) (off on : E → ℂ) : ℂ :=
  (∏ e ∈ selected, on e) * ∏ e ∈ selectedᶜ, off e

/-- The bracket state sum with one factor of `d` per smoothing circle. -/
noncomputable def diagramBracket (circles : Finset E → ℕ) (off on : E → ℂ) (d : ℂ) : ℂ :=
  ∑ selected : Finset E, smoothingWeight selected off on * d ^ circles selected

/-- The weighted two-state Potts sum. At an equal-color crossing its local factor is
`off + d * on`; at an unequal-color crossing it is `off`. -/
noncomputable def checkerboardPotts (ends : E → V × V) (off on : E → ℂ) (d : ℂ) : ℂ :=
  ∑ s : V → ZMod 2, ∏ e, ((if s (ends e).1 = s (ends e).2 then d * on e else 0) + off e)

/-- Summing over spins after expanding the product gives the Fortuin–Kasteleyn state sum,
with all components and all crossing weights counted for the same spanning subgraph. -/
theorem checkerboard_potts_expansion (ends : E → V × V) (off on : E → ℂ) (d : ℂ) :
    checkerboardPotts ends off on d =
      ∑ selected : Finset E, smoothingWeight selected off on *
        d ^ selected.card * (2 : ℂ) ^ selectedComponentCount ends selected := by
  classical
  simp only [checkerboardPotts, Fintype.prod_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun selected _ => ?_
  let w := smoothingWeight selected off on * d ^ selected.card
  have h (s : V → ZMod 2) :
      (∏ e ∈ selected, if s (ends e).1 = s (ends e).2 then d * on e else 0) *
        (∏ e ∈ selectedᶜ, off e) = if CompatibleColoring ends selected s then w else 0 := by
    by_cases hs : CompatibleColoring ends selected s
    · rw [ite_eq_left hs]
      rw [Finset.prod_congr rfl (fun e he => ite_eq_left (hs e he)), Finset.prod_mul_distrib]
      simp only [w, smoothingWeight, Finset.prod_const]
      ring
    · rw [ite_eq_right hs]
      change ¬ ∀ e ∈ selected, s (ends e).1 = s (ends e).2 at hs
      push Not at hs
      obtain ⟨e, he, hneq⟩ := hs
      rw [Finset.prod_eq_zero he (ite_eq_right hneq), zero_mul]
  rw [Finset.sum_congr rfl (fun s _ => h s), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, compatible_coloring_count]
  push_cast
  dsimp [w]
  ring

/-- At `d² = 2`, the planar Euler relation for every smoothing identifies the bracket of
the checkerboard input with its weighted two-state Potts sum up to `d ^ card V`. -/
theorem diagram_bracket_potts (ends : E → V × V)
    (circles : Finset E → ℕ) (off on : E → ℂ) (d : ℂ) (hd : d ^ 2 = 2)
    (hEuler : ∀ selected, circles selected + Fintype.card V =
      2 * selectedComponentCount ends selected + selected.card) :
    d ^ Fintype.card V * diagramBracket circles off on d = checkerboardPotts ends off on d := by
  classical
  rw [diagramBracket, Finset.mul_sum, checkerboard_potts_expansion]
  refine Finset.sum_congr rfl fun selected _ => ?_
  calc
    _ = smoothingWeight selected off on * d ^ (circles selected + Fintype.card V) := by
      rw [pow_add]
      ring
    _ = _ := by rw [hEuler, pow_add, pow_mul, hd]; ring

/-- The crossing weights for the source signs, with the Boolean indicating a negative
crossing. -/
noncomputable def crossingOff (A : ℂ) (negative : Bool) : ℂ :=
  if negative then A⁻¹ else A

/-- The coefficient of the smoothing joining the two black regions across the crossing. -/
noncomputable def crossingOn (A : ℂ) (negative : Bool) : ℂ :=
  crossingOff A (!negative)

/-- The value of a contractible smoothing circle for the bracket. -/
noncomputable def bracketCircle (A : ℂ) : ℂ := -(A ^ 2 + (A ^ 2)⁻¹)

/-- The equal-color weighted Potts factor at a crossing is its absent weight times the
source bond `-A^(-4 b)`, with `b = -1` for the negative crossing. -/
theorem checkerboard_source_bond (A : ℂ) (hA : A ≠ 0) (negative : Bool) :
    crossingOff A negative + bracketCircle A * crossingOn A negative =
      crossingOff A negative * (if negative then -(A ^ 4) else -(A ^ 4)⁻¹) := by
  cases negative <;> simp only [crossingOff, crossingOn, bracketCircle, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  all_goals (field_simp [hA]; ring)

/-- The reference bond at the (q = 2) root is purely imaginary in the sense that its
square equals `-1`. Reversing a crossing negates this bond. -/
private theorem crossing_parameter_relations (A : ℂ) (hA : A ≠ 0)
    (hq : bracketCircle A ^ 2 = 2) :
    -(A ^ 4) = (A ^ 4)⁻¹ ∧ ((A ^ 4)⁻¹) ^ 2 = -1 := by
  have hmul : A ^ 2 * (A ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hA)
  have hinv : ((A ^ 2)⁻¹) ^ 2 = (A ^ 4)⁻¹ := by
    rw [← inv_pow, ← pow_mul]
    norm_num
  have hneg : -(A ^ 4) = (A ^ 4)⁻¹ := by
    rw [← hinv]
    unfold bracketCircle at hq
    linear_combination 2 * hmul - hq
  refine ⟨hneg, ?_⟩
  have hp : A ^ 4 * (A ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hA)
  linear_combination -(A ^ 4)⁻¹ * hneg - hp

/-- The common phase parameter and the crossing signs from the two-state bracket. -/
noncomputable def bracketPhase (A : ℂ) : ℂ := -(A ^ 4)⁻¹

/-- Convert a negative-crossing flag to the sign bit in the Ising coupling. -/
def crossingBit (negative : Bool) : ZMod 2 := if negative then 1 else 0

/-- The signed phase at either crossing has square `-1`. -/
private theorem crossing_phase_sq (A : ℂ) (hA : A ≠ 0) (hq : bracketCircle A ^ 2 = 2)
    (negative : Bool) : (sgn (crossingBit negative) * bracketPhase A) ^ 2 = -1 := by
  rw [bracketPhase, mul_pow, neg_sq, (crossing_parameter_relations A hA hq).2]
  cases negative <;> simp [crossingBit]

/-- The product prefactor in the conversion from checkerboard Potts factors to Ising factors. -/
noncomputable def checkerboardScale (A : ℂ) (negative : E → Bool) : ℂ :=
  ∏ e, crossingOff A (negative e) * ((1 + sgn (crossingBit (negative e)) * bracketPhase A) / 2)

omit [DecidableEq E] in
/-- The conversion prefactor is nonzero at a two-state bracket parameter. -/
theorem checkerboard_scale_ne_zero (A : ℂ) (negative : E → Bool) (hA : A ≠ 0)
    (hq : bracketCircle A ^ 2 = 2) : checkerboardScale A negative ≠ 0 := by
  unfold checkerboardScale
  refine Finset.prod_ne_zero_iff.mpr fun e _ => mul_ne_zero ?_ ?_
  · cases negative e <;> simp [crossingOff, hA]
  · apply div_ne_zero _ (by norm_num)
    intro hzero
    have hz : sgn (crossingBit (negative e)) * bracketPhase A = -1 := by
      linear_combination hzero
    have hs := crossing_phase_sq A hA hq (negative e)
    rw [hz] at hs
    norm_num at hs

omit [DecidableEq E] in
/-- At a two-state bracket parameter the weighted Potts sum is the Ising partition function
on the same black-region endpoints, with crossing signs given by the local smoothing rules. -/
theorem checkerboard_potts_ising (ends : E → V × V) (negative : E → Bool)
    (A : ℂ) (hA : A ≠ 0) (hq : bracketCircle A ^ 2 = 2) :
    checkerboardPotts ends (fun e => crossingOff A (negative e))
        (fun e => crossingOn A (negative e)) (bracketCircle A) =
      partition ends (fun e => crossingBit (negative e)) (checkerboardScale A negative)
        (bracketPhase A) := by
  classical
  have hneg := (crossing_parameter_relations A hA hq).1
  unfold checkerboardPotts partition boltzmann checkerboardScale
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  let u := s (ends e).1
  let v := s (ends e).2
  have hs : sgn (crossingBit (negative e)) * bracketPhase A =
      (if negative e then -(A ^ 4) else -(A ^ 4)⁻¹) := by
    cases negative e <;> simp [crossingBit, bracketPhase, hneg]
  have he := crossing_phase_sq A hA hq (negative e)
  have hchar : edgeFactor ends (fun e => crossingBit (negative e)) s e =
      if u = v then sgn (crossingBit (negative e)) else -sgn (crossingBit (negative e)) := by
    change sgn (crossingBit (negative e) + u + v) = _
    rcases eq_zero_or_one u with hu | hu <;> rcases eq_zero_or_one v with hv | hv <;>
      simp [hu, hv, add_assoc, sgn_add, show (1 : ZMod 2) + 1 = 0 by decide]
  rw [hchar]
  by_cases huv : u = v
  · simp only [u, v] at huv
    simp only [ite_eq_left huv, u, v]
    rw [add_comm, checkerboard_source_bond A hA, ← hs]
    linear_combination -(crossingOff A (negative e) / 2) * he
  · simp only [u, v] at huv
    simp only [ite_eq_right huv, zero_add, u, v]
    linear_combination (crossingOff A (negative e) / 2) * he

/-- The same crossing and smoothing data give the two-state bracket and a quadratic weight
enumerator with complex phase. The geometric input is the Euler relation for each smoothing,
and the weight enumerator uses the endpoint incidence that counts loops twice. -/
theorem checkerboard_bracket_qwgt (ends : E → V × V) (negative : E → Bool)
    (circles : Finset E → ℕ) (A : ℂ) (hA : A ≠ 0) (hq : bracketCircle A ^ 2 = 2)
    (hEuler : ∀ selected, circles selected + Fintype.card V =
      2 * selectedComponentCount ends selected + selected.card) :
    bracketCircle A ^ Fintype.card V *
        diagramBracket circles (fun e => crossingOff A (negative e))
          (fun e => crossingOn A (negative e)) (bracketCircle A) =
      (2 : ℂ) ^ Fintype.card V * checkerboardScale A negative *
        qwgt (endpointIncidence ends) (dg (fun e => crossingBit (negative e))) (bracketPhase A) 1 := by
  rw [diagram_bracket_potts ends _ _ _ _ hq hEuler, checkerboard_potts_ising ends negative A hA hq,
    endpoint_qwgt_partition]

/-- For nonempty smoothings the bracket with the usual circle exponent `circles - 1`
has the same quadratic weight enumerator, with the normalization included in the
left-hand scalar. -/
theorem checkerboard_normalized_bracket_qwgt (ends : E → V × V) (negative : E → Bool)
    (circles : Finset E → ℕ) (A : ℂ) (hA : A ≠ 0) (hq : bracketCircle A ^ 2 = 2)
    (hnonempty : ∀ selected, 0 < circles selected)
    (hEuler : ∀ selected, circles selected + Fintype.card V =
      2 * selectedComponentCount ends selected + selected.card) :
    bracketCircle A ^ (Fintype.card V + 1) *
        diagramBracket (fun selected => circles selected - 1) (fun e => crossingOff A (negative e))
          (fun e => crossingOn A (negative e)) (bracketCircle A) =
      (2 : ℂ) ^ Fintype.card V * checkerboardScale A negative *
        qwgt (endpointIncidence ends) (dg (fun e => crossingBit (negative e))) (bracketPhase A) 1 := by
  let d := bracketCircle A
  let off := fun e => crossingOff A (negative e)
  let on := fun e => crossingOn A (negative e)
  have hnorm : diagramBracket circles off on d =
      d * diagramBracket (fun selected => circles selected - 1) off on d := by
    rw [diagramBracket, diagramBracket, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro selected _
    have hexp : circles selected = circles selected - 1 + 1 := by
      have := hnonempty selected
      omega
    conv_lhs => rw [hexp]
    rw [pow_succ]
    ring
  change d ^ (Fintype.card V + 1) * diagramBracket _ off on d = _
  rw [pow_succ, mul_assoc, ← hnorm]
  exact checkerboard_bracket_qwgt ends negative circles A hA hq hEuler

end Qatlib.Papers.IsingPart03.MainResults
