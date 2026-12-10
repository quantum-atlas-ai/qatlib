/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Qatlib.Papers.StarCut22.MainResults.CutProduct

@[expose] public section

/-!
# A coherent bitplane schedule for the cut product

[StarCut22], Lemma 4.11, uses coherent access to subset sums of the
cut product. Each binary digit of the input is one controlled rectangle.
Loading the three cuts, adding the digit-weighted value and reversing
the loads leaves every temporary register clean.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.GraphQuery.CoherentCutOracle
open Qatlib.Concepts.GateArtifacts.CleanReset (wordPerm)

namespace Qatlib.Papers.StarCut22.MainResults

variable {V X G : Type*} [DecidableEq V]

/-- The input coordinate register, the rectangle addresses, its answer and temporary cuts. -/
abbrev CutDotRegisters (X V R G : Type*) := X × RectangleRegisters V R G

/-- Reversibly place a known pair of addresses in an initially empty address register. -/
def wireAddresses {R : Type*} (addresses : X → Finset V × Finset V) :
    Equiv.Perm (CutDotRegisters X V R G) where
  toFun p := (p.1, ((Equiv.swap (∅, ∅) (addresses p.1) p.2.1.1, p.2.1.2), p.2.2))
  invFun p := (p.1, ((Equiv.swap (∅, ∅) (addresses p.1) p.2.1.1, p.2.1.2), p.2.2))
  left_inv p := by rcases p with ⟨x, ⟨a, y⟩, z⟩; simp [Equiv.swap_apply_self]
  right_inv p := by rcases p with ⟨x, ⟨a, y⟩, z⟩; simp [Equiv.swap_apply_self]

variable [Fintype V] [AddGroup G]

/-- The rectangle block for one bitplane, with the address computation undone. -/
def bitplanePerm (q : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph V) (s : Finset V) (address : X → Finset V) (scale : ℕ) :
    Equiv.Perm (CutDotRegisters X V (ZMod q) G) :=
  let wire := wireAddresses (fun x => (s, address x))
  (wire.trans (Equiv.prodCongr (Equiv.refl X)
    (coherentRectangle encode decode (fun w => ((scale * w : ℕ) : ZMod q)) g))).trans wire.symm

/-- Executing a bitplane at a disjoint address adds its scaled rectangle and resets scratch. -/
theorem bitplane_perm_clean (q : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph V) (s : Finset V) (address : X → Finset V) (scale : ℕ)
    (hcodec : ∀ u, decode (encode (cutValue g u)) = cutValue g u)
    (x : X) (hd : Disjoint s (address x)) (y : ZMod q) :
    bitplanePerm q encode decode g s address scale (x, (((∅, ∅), y), (0, 0, 0))) =
      (x, (((∅, ∅), y + ((scale * crossWeight g s (address x) : ℕ) : ZMod q)), (0, 0, 0))) := by
  unfold bitplanePerm
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, wireAddresses,
    Equiv.coe_fn_mk, Equiv.swap_apply_left]
  rw [coherent_rectangle_clean encode decode (fun w => ((scale * w : ℕ) : ZMod q)) g hd hcodec]
  simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Equiv.refl_apply, Equiv.swap_apply_right]

omit [AddGroup G] in
/-- The successive bitplane addresses and their binary weights. -/
def bitplaneSchedule (s : Finset V) :
    ℕ → (X → V → ℕ) → ℕ → List ((X → Finset V) × ℕ)
  | 0, _, _ => []
  | n + 1, digits, scale =>
    ((fun x => lowDigitShore s (digits x)), scale) ::
      bitplaneSchedule s n (fun x v => digits x v / 2) (2 * scale)

/-- The bitplane word, compiled from rectangle queries and reversible address wiring. -/
def cutDotPerm (q : ℕ) (encode : ℕ → G) (decode : G → ℕ) (g : WeightedGraph V)
    (s : Finset V) (width : ℕ) (digits : X → V → ℕ) (scale : ℕ) :
    Equiv.Perm (CutDotRegisters X V (ZMod q) G) :=
  wordPerm ((bitplaneSchedule s width digits scale).map fun p =>
    bitplanePerm q encode decode g s p.1 p.2)

/-- Count the forward and inverse cut queries in each rectangle used by the word. -/
def cutDotCalls (R : Type*) (encode : ℕ → G) (g : WeightedGraph V)
    (s : Finset V) (width : ℕ) (digits : X → V → ℕ) (scale : ℕ) : ℕ :=
  ((bitplaneSchedule s width digits scale).map fun _ => coherentRectangleQueryCount R encode g).sum

/-- Each of the binary layers makes three forward and three inverse cut queries. -/
theorem cut_dot_calls (R : Type*) (encode : ℕ → G) (g : WeightedGraph V)
    (s : Finset V) (width : ℕ) (digits : X → V → ℕ) (scale : ℕ) :
    cutDotCalls R encode g s width digits scale = 6 * width := by
  induction width generalizing digits scale with
  | zero => simp [cutDotCalls, bitplaneSchedule]
  | succ n ih =>
    simp only [cutDotCalls, bitplaneSchedule, List.map_cons, List.sum_cons,
      coherent_rectangle_query_count]
    change 6 + cutDotCalls R encode g s n (fun x v => digits x v / 2) (2 * scale) = 6 * (n + 1)
    rw [ih, Nat.mul_succ, Nat.add_comm]

/-- The coherent schedule adds the masked adjacency dot product to its answer. -/
theorem cut_dot_perm_clean (q : ℕ) (encode : ℕ → G) (decode : G → ℕ) (g : WeightedGraph V)
    (s : Finset V) (hcodec : ∀ u, decode (encode (cutValue g u)) = cutValue g u)
    (width : ℕ) (digits : X → V → ℕ) (scale : ℕ) (x : X) (y : ZMod q)
    (hwidth : ∀ v, digits x v < 2 ^ width) :
    cutDotPerm q encode decode g s width digits scale (x, (((∅, ∅), y), (0, 0, 0))) =
      (x, (((∅, ∅), y + ((scale * cutProductDot g s (digits x) : ℕ) : ZMod q)), (0, 0, 0))) := by
  induction width generalizing digits scale y with
  | zero =>
    have hz (v : V) : digits x v = 0 := by have hv := hwidth v; simp at hv; omega
    simp [cutDotPerm, bitplaneSchedule, wordPerm, cutProductDot, hz]
  | succ n ih =>
    simp only [cutDotPerm, bitplaneSchedule, List.map_cons, wordPerm, Equiv.trans_apply]
    rw [bitplane_perm_clean q encode decode g s _ scale hcodec x
      (disjoint_low_digit_shore s (digits x))]
    have hdiv (v : V) : digits x v / 2 < 2 ^ n := by
      apply Nat.div_lt_of_lt_mul
      simpa only [pow_succ, Nat.mul_comm] using hwidth v
    change cutDotPerm q encode decode g s n (fun z v => digits z v / 2) (2 * scale)
      (x, (((∅, ∅), y + ((scale * crossWeight g s (lowDigitShore s (digits x)) : ℕ) : ZMod q)),
        (0, 0, 0))) = _
    rw [ih (fun z v => digits z v / 2) (2 * scale) _ hdiv,
      cut_product_dot_low_digit g s (digits x)]
    have hsum :
        scale * crossWeight g s (lowDigitShore s (digits x)) +
            (2 * scale) * cutProductDot g s (fun v => digits x v / 2) =
          scale * (crossWeight g s (lowDigitShore s (digits x)) +
            2 * cutProductDot g s (fun v => digits x v / 2)) := by ring
    rw [add_assoc, ← Nat.cast_add, hsum]

end Qatlib.Papers.StarCut22.MainResults
