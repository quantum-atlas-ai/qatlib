/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.StaticPrograms

@[expose] public section

/-! A finite LCHS grid with a Hadamard-prepared selector and dyadic probability buckets. -/

namespace Qatlib.Concepts.CircuitExport

/-- A contiguous block of selector addresses with the same most significant bits. -/
structure GridPrefix (bits : Nat) where
  free : Nat
  within : free ≤ bits
  highBits : Fin (2 ^ (bits - free))

/-- Decompose a half-open interval into disjoint aligned blocks, pruning empty subtrees. -/
def gridCover {bits : Nat} (lo hi : Nat) : (free : Nat) → (h : free ≤ bits) →
    Fin (2 ^ (bits - free)) → List (GridPrefix bits)
  | 0, h, v =>
    if lo ≤ v.val && v.val < hi then [⟨0, h, v⟩] else []
  | d + 1, h, v =>
    let start := v.val * 2 ^ (d + 1)
    let stop := (v.val + 1) * 2 ^ (d + 1)
    if stop ≤ lo || hi ≤ start then []
    else if lo ≤ start && stop ≤ hi then [⟨d + 1, h, v⟩]
    else
      have splitWidth : bits - d = (bits - (d + 1)) + 1 := by omega
      have bound := v.isLt
      let left : Fin (2 ^ (bits - d)) := ⟨2 * v.val, by rw [splitWidth, Nat.pow_succ]; omega⟩
      let right : Fin (2 ^ (bits - d)) := ⟨2 * v.val + 1, by rw [splitWidth, Nat.pow_succ]; omega⟩
      gridCover lo hi d (by omega) left ++ gridCover lo hi d (by omega) right

/-- Exact rational grid points before the transcendental Cauchy normalization. -/
def gridPoint (cutoff nodes : Nat) (j : Fin nodes) : Rat :=
  -(cutoff : Rat) + 2 * cutoff * j.val / nodes

/-- Positive unnormalized selector weight at a grid point. -/
def gridWeight (cutoff nodes : Nat) (j : Fin nodes) : Rat :=
  let k := gridPoint cutoff nodes j
  1 / (1 + k * k)

/-- Use at least sixteen selector addresses per node per inverse unit of requested error. -/
def selectorWidth (nodes : Nat) (precision : Rat) : Nat :=
  let addresses := ((16 * nodes : Nat) / precision : Rat).ceil.toNat
  if addresses ≤ 1 then 0 else (addresses - 1).log2 + 1

/-- Node probabilities are differences of rounded cumulative weights. -/
def gridBoundaries (cutoff nodes bits : Nat) : List Nat := Id.run do
  let weights := (List.finRange nodes).map (gridWeight cutoff nodes)
  let mass := weights.sum
  let mut cumulative : Rat := 0
  let mut endpoints := #[0]
  for w in weights do
    cumulative := cumulative + w
    endpoints := endpoints.push (((2 ^ bits : Nat) * cumulative / mass : Rat).floor.toNat)
  return endpoints.toList

/-- The executable outer scale approximates the common factor 1/π by 7/22. -/
def gridScale (cutoff nodes : Nat) : Rat :=
  (2 * cutoff : Nat) / (nodes : Rat) * ((List.finRange nodes).map (gridWeight cutoff nodes)).sum * (7 / 22)

/-- Unitary Hamiltonian-simulation branches are scale-one block encodings. -/
def gridSlots (nodes : Nat) : List Slot :=
  (List.finRange nodes).map fun j =>
    ⟨s!"lchs_grid_node_{j.val}", [⟨"target", 1⟩], .blockEncoding 1, true, true⟩

/-- A node's position among the slot declarations. -/
def gridIndex {nodes : Nat} (j : Fin nodes) : Fin (gridSlots nodes).length :=
  ⟨j.val, by simp [gridSlots]⟩

/-- The grid branches all act on one public target qubit. -/
theorem gridSlot_width {nodes : Nat} (j : Fin nodes) : (gridSlots nodes)[gridIndex j].width = 1 := by
  simp [gridSlots, gridIndex, Slot.width]

/-- Embed a call to one node on target wire zero. -/
def gridBranch {bits nodes : Nat} (j : Fin nodes) : Circuit (gridSlots nodes) (1 + bits) :=
  .call (gridIndex j) ((gridSlot_width j).symm ▸ View.slice 0 1 (by omega))

/-- The target occupies wire zero and the low selector bit occupies wire one. -/
def gridSelectNode {bits nodes : Nat} (j : Fin nodes) (chunk : GridPrefix bits) :
    Circuit (gridSlots nodes) (1 + bits) :=
  let call : Circuit (gridSlots nodes) (1 + bits) := gridBranch j
  if chunk.free = bits then call else
    .control (View.slice (1 + chunk.free) (bits - chunk.free) (by have := chunk.within; omega))
      chunk.highBits call

/-- Each pair describes a single node call activated by a prefix of the selector. -/
def gridSchedule (cutoff nodes bits : Nat) : List (Fin nodes × GridPrefix bits) :=
  let boundaries := gridBoundaries cutoff nodes bits
  (List.finRange nodes).flatMap fun j =>
    let chunks := gridCover (boundaries[j.val]?.getD 0) (boundaries[j.val + 1]?.getD 0)
      bits (Nat.le_refl bits) ⟨0, Nat.two_pow_pos _⟩
    chunks.map (j, ·)

/-- Generate a SELECT body without enumerating the selector's computational basis. -/
def gridSelect (cutoff nodes bits : Nat) : Circuit (gridSlots nodes) (1 + bits) :=
  .ofList ((gridSchedule cutoff nodes bits).map fun (j, chunk) => gridSelectNode j chunk)

/-- An open LCHS kernel on one target with normalized branches and explicit selector wires. -/
def gridProgram (cutoff nodes : Nat) (precision : Rat) : ModuleProgram :=
  let bits := selectorWidth nodes precision
  let sig := unitarySlot "lchs_grid" [⟨"target", 1⟩, ⟨"selector", bits⟩]
  let prep : Circuit (gridSlots nodes) (1 + bits) := .h (View.slice 1 bits (by omega))
  let body := Circuit.ofList [prep, gridSelect cutoff nodes bits, prep.adjoint]
  ⟨gridSlots nodes, gridSlots nodes, .empty,
    ⟨sig, [], by simpa [sig, unitarySlot, Slot.width] using body⟩, none⟩

end Qatlib.Concepts.CircuitExport
