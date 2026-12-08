/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilRun
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilDecode

@[expose] public section

/-!
# The stencil scanner follows the original source gate order

The output of a successful scan of the shared endpoint addresses
in [AharonovEtAl2007Adiabatic], Theorem 3.1, is the list of physical
local stencils in exactly the order expected by the matrix entry emitter.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.StencilMachine

/-- The propagation address for a gate in the normalized ordered wire table. -/
def propAddress {n L : ℕ} (wires : Fin L → Fin n × Fin n) (l : Fin L) : ClockTermCode n L :=
  .propagation l (wires l).1 (wires l).2

/-- The shared penalties after the propagation addresses. -/
def penaltyCodes (n L : ℕ) : List (ClockTermCode n L) :=
  (List.finRange n).map .input ++ (List.finRange (L - 1)).map .clockPenalty

/-- Any suffix of input or clock penalty addresses resolves without consuming gate labels. -/
private theorem resolve_penalty_prefix {g n L : ℕ} {α : Type} (first : Bool)
    (hL : 2 ≤ L) (labels : Fin L → Fin g) (xs : List α) (encode : α → ClockTermCode n L)
    (suffix : List (ClockTermCode n L)) (rs : List (ClockLocalRecord (Fin g)))
    (hkind : ∀ x, resolveTerm first (encode x) [] =
      some (first, [], (ClockTermCode.tagAddress hL labels (encode x)).2))
    (h : resolve first suffix [] = some rs) :
    resolve first (xs.map encode ++ suffix) [] =
      some (((xs.map encode).map fun a => (ClockTermCode.tagAddress hL labels a).2) ++ rs) := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih =>
    simp [resolve, hkind, ih]

/-- Both kinds of penalty appear in the decoded list with their original order. -/
private theorem resolve_penalties {g n L : ℕ} (first : Bool) (hL : 2 ≤ L) (labels : Fin L → Fin g) :
    resolve first (penaltyCodes n L) [] =
      some ((penaltyCodes n L).map fun a => (ClockTermCode.tagAddress hL labels a).2) := by
  have h := resolve_penalty_prefix first hL labels (List.finRange (L - 1)) .clockPenalty
    ([] : List (ClockTermCode n L)) [] (fun _ => rfl) rfl
  simp only [List.append_nil] at h
  have h' := resolve_penalty_prefix first hL labels (List.finRange n) .input
    ((List.finRange (L - 1)).map .clockPenalty) _ (fun _ => rfl) h
  simpa only [penaltyCodes, List.map_append] using h'

/-- The position in a suffix establishes whether its head is the last gate. -/
private theorem tail_empty {L start : ℕ} (ls : List (Fin L))
    (h : start + (ls.length + 1) = L) :
    ls.isEmpty = (start == L - 1) := by
  cases ls with
  | nil =>
    have he : start = L - 1 := by simp at h; omega
    simp [he]
  | cons l ls =>
    have hn : start ≠ L - 1 := by simp only [List.length_cons] at h; omega
    exact (beq_false_of_ne hn).symm

/-- The consecutive source addresses select the correct first, intermediate,
and last gate stencils, while the remaining penalties have no gate labels. -/
private theorem resolve_ordered {g n L : ℕ} (hL : 2 ≤ L) (labels : Fin L → Fin g)
    (wires : Fin L → Fin n × Fin n) (ls : List (Fin L)) (start : ℕ)
    (hseq : ls.map Fin.val = List.range' start ls.length)
    (hlen : start + ls.length = L) :
    resolve (start == 0) (ls.map (propAddress wires) ++ penaltyCodes n L) (ls.map labels) =
      some ((ls.map (propAddress wires) ++ penaltyCodes n L).map
        fun a => (ClockTermCode.tagAddress hL labels a).2) := by
  induction ls generalizing start with
  | nil => exact resolve_penalties (start == 0) hL labels
  | cons l ls ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hseq
    simp only [List.length_cons] at hlen
    have hEnd := tail_empty ls hlen
    have hTail := ih (start + 1) hseq.2 (by omega)
    have hRecord : propRecord (start == 0) ls.isEmpty (labels l) =
        (ClockTermCode.tagAddress hL labels (propAddress wires l)).2 := by
      rw [hEnd, ← hseq.1]
      by_cases hfirst : l.val = 0
      · simp [propRecord, ClockTermCode.tagAddress, propAddress, ClockTermCode.coeffLayout, hfirst]
      · by_cases hlast : l.val = L - 1
        · have hn : L - 1 ≠ 0 := by omega
          simp [propRecord, ClockTermCode.tagAddress, propAddress, ClockTermCode.coeffLayout, hlast, hn]
        · simp [propRecord, ClockTermCode.tagAddress, propAddress, ClockTermCode.coeffLayout, hfirst,
            hlast, beq_false_of_ne hfirst, beq_false_of_ne hlast]
    have hNext : ((start + 1) == 0) = false := by
      exact beq_false_of_ne (by omega)
    rw [hNext] at hTail
    simp only [List.map_cons, List.cons_append, resolve, resolveTerm, propAddress, List.isEmpty_map,
      hRecord]
    change (resolve false (ls.map (propAddress wires) ++ penaltyCodes n L) (ls.map labels)).bind
      (fun rest => some ((ClockTermCode.tagAddress hL labels (propAddress wires l)).2 :: rest)) = _
    rw [hTail]
    rfl

/-- The usual ordered gate list is actually decoded with its original fixed-table labels. -/
theorem resolve_shared {g n L : ℕ} (hL : 2 ≤ L) (labels : Fin L → Fin g)
    (wires : Fin L → Fin n × Fin n) :
    let addresses := ClockTermCode.clockInit :: ClockTermCode.final wires
    resolve true addresses ((List.finRange L).map labels) =
      some (addresses.map fun a => (ClockTermCode.tagAddress hL labels a).2) := by
  intro addresses
  have hseq : (List.finRange L).map Fin.val = List.range' 0 (List.finRange L).length := by
    apply List.ext_getElem
    · simp
    · intro k h₁ h₂
      simp
  have h := resolve_ordered hL labels wires (List.finRange L) 0 hseq (by simp)
  have hfinal : ClockTermCode.final wires =
      (List.finRange L).map (propAddress wires) ++ penaltyCodes n L := by
    simp only [ClockTermCode.final, penaltyCodes, List.append_assoc]
    rfl
  change resolve true (.clockInit :: ClockTermCode.final wires) ((List.finRange L).map labels) =
    some ((.clockInit :: ClockTermCode.final wires).map fun a => (ClockTermCode.tagAddress hL labels a).2)
  rw [hfinal]
  simp only [resolve, resolveTerm, List.map_cons]
  change (resolve true ((List.finRange L).map (propAddress wires) ++ penaltyCodes n L)
    ((List.finRange L).map labels)).bind (fun rest => some (.clockInit :: rest)) = _
  rw [show resolve true _ _ = _ from h]
  rfl

end Qatlib.Papers.AdiabEquiv04.MainResults.StencilMachine
