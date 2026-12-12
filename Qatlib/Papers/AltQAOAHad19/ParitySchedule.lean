/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# One-hot parity-ring and phase-separator schedules

[HadfieldEtAl2019], Sections 4.1.1 and 4.1.2, index a gate by a vertex
and starting color for the XY ring, and by a graph edge and color for the ZZ
phase separator. The wraparound XY gate uses a third layer only on odd rings.
For the phase separator the schedule consumes a proper edge coloring.
Sections 4.2.2, 4.3.2 and 4.4.3 count controlled moves at their source-level
arity. The supports account for both neighbor-control bits in Equation (42)
and distinguish non-wrapping TSP swaps from a cyclic schedule.

[Versioned source](https://arxiv.org/abs/1709.03489v2)
-/

@[expose] public section
namespace Qatlib.Papers.AltQAOAHad19

/-- The successor color, including the edge from the last color back to zero. -/
def ringNext {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

/-- The coordinate of the successor is the next index, with wraparound at the register bound. -/
private theorem ring_next_val {k : ℕ} (i : Fin k) :
    (ringNext i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  by_cases h : i.val + 1 < k <;> simp [ringNext, h]

/-- Even and odd starting colors alternate, with an odd ring's wrap edge in a third layer. -/
def ringLayer {k : ℕ} (i : Fin k) : ℕ :=
  if i.val + 1 = k ∧ k % 2 = 1 then 2 else i.val % 2

/-- The source schedule uses two layers for even rings and three for odd rings. -/
theorem ring_layer_lt {k : ℕ} (i : Fin k) :
    ringLayer i < if k % 2 = 0 then 2 else 3 := by
  unfold ringLayer
  split <;> split <;> omega

/-- Distinct equally layered ring gates have no endpoint in common. -/
theorem ring_layer_disjoint {k : ℕ} {i j : Fin k} (hne : i ≠ j)
    (hl : ringLayer i = ringLayer j) :
    i ≠ ringNext j ∧ ringNext i ≠ j ∧ ringNext i ≠ ringNext j := by
  have hi := i.isLt
  have hj := j.isLt
  have hval : i.val ≠ j.val := fun e => hne (Fin.ext e)
  unfold ringLayer at hl
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have hv := congrArg Fin.val he
  all_goals
    simp only [ring_next_val] at hv
    split at hl <;> split at hl <;> split at hv <;> (try split at hv) <;> omega

/-- The actual wire pair of a parity-ring gate at a vertex and starting color. -/
def ringWires {n k : ℕ} (gate : Fin n × Fin k) : (Fin n × Fin k) × (Fin n × Fin k) :=
  (gate, (gate.1, ringNext gate.2))

/-- The one-hot register has one wire and the parity-ring schedule one gate per vertex-color pair. -/
theorem ring_gate_count (n k : ℕ) :
    Fintype.card (Fin n × Fin k) = n * k := by simp

/-- Simultaneous XY gates on distinct vertex-color pairs have disjoint supports. -/
theorem parallel_ring_wires {n k : ℕ} {u v : Fin n × Fin k} (hne : u ≠ v)
    (hl : ringLayer u.2 = ringLayer v.2) :
    (ringWires u).1 ≠ (ringWires v).1 ∧
    (ringWires u).1 ≠ (ringWires v).2 ∧
    (ringWires u).2 ≠ (ringWires v).1 ∧
    (ringWires u).2 ≠ (ringWires v).2 := by
  by_cases huv : u.1 = v.1
  · have hc : u.2 ≠ v.2 := fun he => hne (Prod.ext huv he)
    obtain ⟨h₁, h₂, h₃⟩ := ring_layer_disjoint hc hl
    exact ⟨hne, fun h => h₁ (congrArg Prod.snd h),
      fun h => h₂ (congrArg Prod.snd h), fun h => h₃ (congrArg Prod.snd h)⟩
  · refine ⟨hne, ?_, ?_, ?_⟩
    all_goals
      intro he
      have first := congrArg (fun pair : Fin n × Fin k => pair.1) he
      exact huv first

/-- The actual wire pair of one ZZ term for a graph edge and a color. -/
def phaseWires {n m k : ℕ} (endpoints : Fin m → Bool → Fin n)
    (gate : Fin m × Fin k) (side : Bool) : Fin n × Fin k :=
  (endpoints gate.1 side, gate.2)

/-- A proper edge coloring induces physically disjoint layers of the ZZ phase-separator word. -/
theorem parallel_phase_wires {n m k d : ℕ} (endpoints : Fin m → Bool → Fin n)
    (edgeLayer : Fin m → Fin (d + 1))
    (proper : ∀ i j, i ≠ j → edgeLayer i = edgeLayer j →
      ∀ a b, endpoints i a ≠ endpoints j b)
    {g h : Fin m × Fin k} (hne : g ≠ h) (hl : edgeLayer g.1 = edgeLayer h.1)
    (a b : Bool) : phaseWires endpoints g a ≠ phaseWires endpoints h b := by
  intro he
  have hc : g.2 = h.2 := congrArg (fun pair : Fin n × Fin k => pair.2) he
  have hedges : g.1 ≠ h.1 := fun hs => hne (Prod.ext hs hc)
  exact proper g.1 h.1 hedges hl a b (congrArg (fun pair : Fin n × Fin k => pair.1) he)

/-- There is one ZZ gate per edge and color, yielding the count of Section 4.1.2. -/
theorem phase_gate_count (m k : ℕ) :
    Fintype.card (Fin m × Fin k) = m * k := by simp

/-- The independent-set mixer for a vertex reads all its neighbors and acts on that vertex. -/
def independentSupport {n : ℕ} (neighbors : Fin n → Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  insert v (neighbors v)

/-- The independent-set mixer uses one controlled rotation per vertex and at most D plus one
wires, including its target, when no vertex is its own neighbor. -/
theorem independent_mixer_counts {n d : ℕ} (neighbors : Fin n → Finset (Fin n))
    (loopFree : ∀ v, v ∉ neighbors v) (degreeBound : ∀ v, (neighbors v).card ≤ d) :
    Fintype.card (Fin n) = n ∧ ∀ v, (independentSupport neighbors v).card ≤ d + 1 := by
  refine ⟨by simp, ?_⟩
  intro v
  rw [independentSupport, Finset.card_insert_of_notMem (loopFree v)]
  exact Nat.add_le_add_right (degreeBound v) 1

/-- A one-hot coloring mixer acts on the two given target colors after reading every specified
control color on each neighboring vertex. -/
def coloringSupport {n k : ℕ} (neighbors : Fin n → Finset (Fin n)) (v : Fin n)
    (controls targets : Finset (Fin k)) : Finset (Fin n × Fin k) :=
  ((neighbors v).product controls) ∪ (({v} : Finset (Fin n)).product targets)

/-- The two vertex regions are disjoint and the actual coloring support has the exact size
given by the neighborhood product plus the target colors. -/
theorem coloring_support_count {n k : ℕ} (neighbors : Fin n → Finset (Fin n)) (v : Fin n)
    (loopFree : v ∉ neighbors v) (controls targets : Finset (Fin k)) :
    (coloringSupport neighbors v controls targets).card =
      (neighbors v).card * controls.card + targets.card := by
  have hdis : Disjoint ((neighbors v).product controls)
      (({v} : Finset (Fin n)).product targets) := by
    rw [Finset.disjoint_left]
    intro pair h₁ h₂
    have hn := (Finset.mem_product.mp h₁).1
    have hv : pair.1 = v := by simpa using (Finset.mem_product.mp h₂).1
    exact loopFree (hv ▸ hn)
  rw [coloringSupport, Finset.card_union_of_disjoint hdis]
  simp

/-- The null-swap reading one color has degree-many controls, whereas the two-color swap of
Equation (42) reads both colors on every neighbor. Each uses two targets. -/
theorem null_and_color_swap_support {n k : ℕ} (neighbors : Fin n → Finset (Fin n))
    (v : Fin n) (loopFree : v ∉ neighbors v) {a b : Fin k} (hab : a ≠ b) :
    (coloringSupport neighbors v {a} {a, b}).card = (neighbors v).card + 2 ∧
    (coloringSupport neighbors v {a, b} {a, b}).card = 2 * (neighbors v).card + 2 := by
  rw [coloring_support_count _ _ loopFree, coloring_support_count _ _ loopFree]
  simp [hab, Nat.mul_comm]

/-- The number of null swaps, minimum-coloring swaps, and non-wrapping TSP partial swaps,
respectively, in their source-level gate sets. -/
theorem partial_swap_counts (n k : ℕ) :
    Fintype.card (Fin n × Fin k) = n * k ∧
      Fintype.card (Fin n × (Finset.univ.powersetCard 2 : Finset (Finset (Fin k)))) =
        n * k.choose 2 ∧
      Fintype.card (Fin (n - 1) × (Finset.univ.powersetCard 2 : Finset (Finset (Fin n)))) =
        (n - 1) * n.choose 2 := by
  simp

end Qatlib.Papers.AltQAOAHad19
