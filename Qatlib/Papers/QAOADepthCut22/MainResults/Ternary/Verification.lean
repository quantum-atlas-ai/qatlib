/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Coefficients

@[expose] public section

/-!
# Checking an interval transcript by induction on column number

Each coefficient check depends only on the current pair of angles
and the preceding response. The final assertion identifies the entries
with the original infinite-degree moment matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

namespace Table

/-- Enclosures available after t columns. -/
def Certified (T : Table) (P : Input) (t : ℕ) : Prop :=
  T.drive.Covers t P.drive ∧
  (∀ i < t, (T.initial i).Covers (P.initial i)) ∧
  (∀ i < t, Encloses (T.value t i) (P.read t i))

/-- No entries are required at length zero. -/
theorem start (T : Table) (P : Input) : T.Certified P 0 := by
  refine ⟨⟨?_,fun _ h => by omega,fun _ _ _ h => by omega⟩,fun _ h => by omega,
    fun _ h => by omega⟩
  intro x a h
  have hh := h.divide (show 0 < 2 by decide)
  rw [Nat.cast_ofNat] at hh
  exact hh

variable {T : Table} {P : Input} {t : ℕ}

private theorem extend (h : T.Certified P t) (hv : T.Valid t) (ha : T.Angles P (t+1))
    (hm : ∀ i < t, P.matrix i t = P.read t i) :
    T.drive.Covers (t+1) P.drive ∧ ∀ i < t+1, (T.initial i).Covers (P.initial i) := by
  have hu := ha t (Nat.lt_succ_self _)
  refine ⟨⟨h.1.1,?_,?_⟩,?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · exact h.1.2.1 _ hlt
    exact hv.rotation hu.1
  · intro i j hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt|rfl
    · exact h.1.2.2 i j hi hlt
    apply hv.link ha hi
    rw [hm i hi]
    exact h.2.2 i hi
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · exact h.2.1 _ hlt
    exact hv.initial hu.2

private theorem root_sound (hd : T.drive.Covers (t+1) P.drive)
    (hf : ∀ i < t+1, (T.initial i).Covers (P.initial i)) :
    (T.kick t).Holds (P.kick t) ∧ (T.root t).Covers t (P.root t) := by
  have hs := (hd.2.1 t (Nat.lt_succ_self _)).2
  have hh := (hs.mul (hf t (Nat.lt_succ_self _)).2.2.1).neg
  have hi : ∀ i < t, (T.shifted t i).Covers (P.adjust P.initial t false i) :=
    fun i h => (hf i (Nat.lt_succ_of_lt h)).combine (hd.2.2 i t h (Nat.lt_succ_self _) false)
  exact ⟨hh,hd.restrict.scan hi (Four.covers_plus hh)⟩

private theorem merge_sound (h : T.Certified P t) (hc : (T.drive.c t).Holds (P.drive.c t))
    (hk : (T.kick t).Holds (P.kick t)) (hr : (T.root t).Covers t (P.root t))
    (i : ℕ) (hi : i < t+1) :
    Encloses (T.merge t (T.root t) i) (P.read (t+1) i) := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
  · have hp := h.2.2 i hlt
    have hq := hr.2 i hlt
    rw [P.advance_old t hlt,merge,ite_eq_right hlt.ne]
    simp only [Encloses,unpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    exact ⟨((hc.mul hp.1).add hq.1).trim,((hc.mul hp.2).add hq.2).trim⟩
  · rw [P.advance_last,merge,ite_eq_left rfl]
    exact ⟨hc.trim,(hk.mul (hr.1.2.2.1.add hr.1.2.2.2)).trim⟩

/-- Replay one new interval row using the certified preceding row. -/
theorem Certified.advance (h : T.Certified P t) (hv : T.Valid t)
    (ha : T.Angles P (t+1)) (hm : ∀ i < t, P.matrix i t = P.read t i)
    (hr : T.Replays t (T.root t)) : T.Certified P (t+1) := by
  obtain ⟨hd,hf⟩ := extend h hv ha hm
  obtain ⟨hk,hq⟩ := root_sound hd hf
  refine ⟨hd,hf,fun i hi => ?_⟩
  rw [show T.value (t+1) i = _ from hr ⟨i,hi⟩]
  exact merge_sound h (hd.2.1 _ (Nat.lt_succ_self _)).1 hk hq i hi

/-- Fully checked transcripts bound the actual center-row entries,
without an assumption on the earlier exact matrix elements. -/
theorem enclose {p : ℕ} (β γ : Fin p → ℝ) (ha : T.Angles (Input.physical β γ) p)
    (checks : ∀ t < p, T.Valid t ∧ T.Replays t (T.root t)) (i : Fin p) :
    Encloses (T.value p i) (G β γ p (middle p) (left i)) := by
  have h (t : ℕ) (ht : t ≤ p) : T.Certified (Input.physical β γ) t := by
    induction t with
    | zero => exact start _ _
    | succ t ih =>
      have lt : t < p := ht
      exact (ih lt.le).advance (checks t lt).1 (fun _ hj => ha _ (lt_of_lt_of_le hj ht))
        (fun i hi => Input.physical_column β γ i t hi lt) (checks t lt).2
  rw [← Input.physical_center]
  exact (h p le_rfl).2.2 i i.isLt

end Table

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
