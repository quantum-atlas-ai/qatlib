/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Branches
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Prefix

@[expose] public section

/-!
# The unmarked and marked transport identities

A mark strictly before the removed pair propagates unchanged.
A mark at the pair becomes one real diagonal contribution and an
imaginary difference of the two unequal orientations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

namespace Four

/-- Sum and difference exchange under multiplication by the forward
spin at an aligned site. The extra factor −i is handled outside. -/
def exchange (v : Four ℝ) : Four ℝ := ⟨v.z,-v.a,0,0⟩

theorem part_marked (v : Four ℝ) (f : Field ℝ) :
    Chain.part none (fun x => (f.atPair x * spin x.1) * v.source x) =
      fun y => -Complex.I * (v.aligned f).exchange.source y := by
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [Chain.part,key,Field.atPair,source,exchange,aligned,spin,Complex.mul_re,Complex.mul_im] <;> ring

theorem part_signed (d : Bool) (v : Four ℝ) (f : Field ℝ) :
    Chain.part (some d) (fun x => (f.atPair x * spin x.1) * v.source x) =
      fun y => spin d * Chain.part (some d) (fun x => f.atPair x * v.source x) y := by
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> cases d <;> simp [Chain.part,key,spin]

end Four

namespace Chain

theorem scale (L : Chain) (t : ℕ) (z : ℂ) (B : Site → ℂ) :
    L.sum t (fun y => z * B y) = z * L.sum t B := by
  rw [sum,sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _)

theorem drop_mark (L : Chain) (t : ℕ) (B : Site → ℂ) :
    (L.mark t).sum t B = L.sum t B :=
  localize_same _ _ _ _ fun _ hi _ => ite_eq_right hi.ne

theorem shift_mark (L : Chain) (r t : ℕ) (d : Option Bool) :
    (L.mark r).shift t d = (L.shift t d).mark r := by
  have hs : ((L.mark r).shift t d).single = ((L.shift t d).mark r).single := by
    funext i x
    have he : (L.mark r).edge = L.edge := rfl
    simp only [shift,he]
    simp only [mark,localize]
    ring
  exact congrArg (fun w => Chain.mk L.angle w L.link) hs

end Chain

namespace Input

variable (P : Input) (u : ℕ → Field ℝ) (t : ℕ)

/-- Rotation at site t. -/
def twist (v : Four ℝ) := v.rotate (Real.cos (2*P.beta t)) (Real.sin (2*P.beta t))

private theorem next_eq (v : Four ℝ) :
    (P.tilt u).next t v.source = fun x => (u t).atPair x * (P.twist t v).source x := by
  funext x
  rw [Chain.next,Four.rotation]
  rfl

/-- Contract an unmarked site using only the three new boundary vectors. -/
theorem transport (v : Four ℝ) :
    let w := P.twist t v
    (P.tilt u).sum (t+1) v.source =
      (P.tilt u).sum t (w.aligned (u t)).source +
      (P.tilt (P.adjust u t false)).sum t (w.pos ((u t).l/2)).source +
      (P.tilt (P.adjust u t true)).sum t (w.neg ((u t).r/2)).source := by
  dsimp only
  rw [Chain.split,next_eq,Four.part_aligned,Four.part_pos,Four.part_neg,
    tilt_adjust,tilt_adjust]

/-- Contracting an inner site leaves an earlier mark unchanged. -/
theorem transport_before (v : Four ℝ) {r : ℕ} (hr : r < t) :
    let w := P.twist t v
    ((P.tilt u).mark r).sum (t+1) v.source =
      ((P.tilt u).mark r).sum t (w.aligned (u t)).source +
      ((P.tilt (P.adjust u t false)).mark r).sum t (w.pos ((u t).l/2)).source +
      ((P.tilt (P.adjust u t true)).mark r).sum t (w.neg ((u t).r/2)).source := by
  have he : ((P.tilt u).mark r).next t v.source = (P.tilt u).next t v.source := by
    funext x
    simp [Chain.next,Chain.mark,Chain.localize,hr.ne']
  dsimp only
  rw [Chain.split,he,next_eq,Four.part_aligned,Four.part_pos,Four.part_neg,
    Chain.shift_mark,Chain.shift_mark,tilt_adjust,tilt_adjust]

/-- Contracting the marked site exposes three unmarked prefix sums. -/
theorem transport_here (v : Four ℝ) :
    let w := P.twist t v
    ((P.tilt u).mark t).sum (t+1) v.source =
      -Complex.I * (P.tilt u).sum t (w.aligned (u t)).exchange.source +
      (P.tilt (P.adjust u t false)).sum t (w.pos ((u t).l/2)).source -
      (P.tilt (P.adjust u t true)).sum t (w.neg ((u t).r/2)).source := by
  have he : ((P.tilt u).mark t).next t v.source =
      fun x => ((u t).atPair x * spin x.1) * (P.twist t v).source x := by
    funext x
    rw [Chain.next,Four.rotation]
    simp [Chain.mark,Chain.localize,tilt,chain,twist]
  dsimp only
  rw [Chain.split,he,Four.part_marked,Four.part_signed,Four.part_signed,
    Four.part_pos,Four.part_neg,Chain.shift_mark,Chain.shift_mark,
    Chain.drop_mark,Chain.drop_mark,Chain.drop_mark,tilt_adjust,tilt_adjust,
    Chain.scale,Chain.scale,Chain.scale]
  simp [spin,sub_eq_add_neg]

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
