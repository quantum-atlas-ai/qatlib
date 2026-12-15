/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.GroupTheory.Perm.Fin
public import Qatlib.Papers.DiracLatGas13.MainResults.ChiralCollide

@[expose] public section

/-!
# Finite stream-and-collide gate words

[Yepez, Equation (23)](https://arxiv.org/pdf/1307.3595v1#page=5)
gives site and chirality indices for the occupation-register SWAPs.
At seven sites the printed word leaves an interior one-particle ket
fixed, whereas translation sends it to the next interior site.

The corrected occupation-register word applies the Appendix C
collision matrix at each site and realizes the opposite translations
by adjacent swaps. Its lane words have exactly one fewer gate than
the number of sites.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.DiracLatGas13.MainResults

/-- Occupancy words over both chiral wires at each physical site. -/
abbrev GasWord (L : ℕ) := (Fin L × Bool) → Bool

/-- The occupation basis permutation for swapping two actual lattice wires. -/
def gasSwap {L : ℕ} (i j : Fin L × Bool) (b : GasWord L) : GasWord L :=
  fun k => b (Equiv.swap i j k)

/-- Applying the same local wire swap twice restores all occupations. -/
theorem gas_swap_involutive {L : ℕ} (i j : Fin L × Bool) :
    Function.Involutive (gasSwap i j) := by
  intro b
  funext k
  simp [gasSwap]

/-- A word of physical gas-register SWAP instructions. -/
noncomputable def gasSwapWord {L : ℕ} (pairs : List ((Fin L × Bool) × (Fin L × Bool))) :
    Circuit (GasWord L) :=
  pairs.map fun p => Step.gate (permMatrix (gasSwap p.1 p.2))

/-- The circuit transports the occupation basis state by its ordered SWAPs. -/
theorem gas_swap_word_on_ket {L : ℕ} (pairs : List ((Fin L × Bool) × (Fin L × Bool)))
    (b : GasWord L) :
    Run 1 (gasSwapWord pairs) (Ket b) =
      Ket (pairs.foldl (fun s p => gasSwap p.1 p.2 s) b) := by
  induction pairs generalizing b with
  | nil => rfl
  | cons p ps ih =>
    rw [show gasSwapWord (p :: ps) =
      Step.gate (permMatrix (gasSwap p.1 p.2)) :: gasSwapWord ps from rfl,
      run_gate, applyGate_permMatrix_ket (gas_swap_involutive p.1 p.2)]
    exact ih _

/-- For seven sites, the printed limits of Eq. (23) produce exactly these four pairs
on the selected chirality. The endpoints are written as site and chirality. -/
def printedStreamSeven (a : Bool) : List ((Fin 7 × Bool) × (Fin 7 × Bool)) :=
  [((0,a),(1,a)), ((1,a),(2,a)), ((2,a),(3,a)), ((3,a),(4,a))]

/-- Encode a single occupied wire in the source occupation basis. -/
def oneOccupied {L : ℕ} (i : Fin L × Bool) : GasWord L := fun k => decide (k = i)

/-- The printed seven-site stream word fixes an excitation at the interior site five,
although the right translation should send that excitation to site six. -/
theorem printed_stream_seven_fixes_interior (a : Bool) :
    Run 1 (gasSwapWord (printedStreamSeven a)) (Ket (oneOccupied (5,a))) =
      Ket (oneOccupied (5,a)) := by
  rw [gas_swap_word_on_ket]
  congr 1
  cases a <;> decide

/-- The two interior one-excitation states are distinct physical vectors. -/
theorem one_occupied_interior_distinct (a : Bool) :
    (Ket (oneOccupied (5,a) : GasWord 7)) ≠ Ket (oneOccupied (6,a)) := by
  intro h
  have hb : (oneOccupied (5,a) : GasWord 7) ≠ oneOccupied (6,a) := by
    cases a <;> decide
  have h0 := congrFun h (oneOccupied (5,a))
  simp [Ket, hb] at h0

/-- The finite gate word in printed Eq. (23) is not the described stream action on
a concrete interior state. The discrepancy is independent of endpoint wraparound. -/
theorem printed_stream_seven_counterexample (a : Bool) :
    Run 1 (gasSwapWord (printedStreamSeven a)) (Ket (oneOccupied (5,a))) ≠
      Ket (oneOccupied (6,a)) := by
  rw [printed_stream_seven_fixes_interior]
  exact one_occupied_interior_distinct a

end Qatlib.Papers.DiracLatGas13.MainResults
namespace Qatlib.Papers.DiracLatGas13.MainResults

/-- The right stream of a prefix uses the adjacent SWAPs in descending order. -/
def gasStreamPairs (L : ℕ) (a : Bool) : (m : ℕ) → m < L →
    List ((Fin L × Bool) × (Fin L × Bool))
  | 0, _ => []
  | m + 1, h => ((⟨m, by omega⟩,a),(⟨m + 1,h⟩,a)) ::
      gasStreamPairs L a m (by omega)

/-- The printed lattice uses one wire pair per site. -/
theorem gas_wire_card (L : ℕ) : Fintype.card (Fin L × Bool) = 2 * L := by
  simp [Nat.mul_comm]

/-- A SWAP-only circuit counts each pair exactly once and makes no oracle queries. -/
theorem gas_swap_word_counts {L : ℕ} (pairs : List ((Fin L × Bool) × (Fin L × Bool))) :
    GateCount (gasSwapWord pairs) = pairs.length ∧ QueryCount (gasSwapWord pairs) = 0 := by
  induction pairs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [show gasSwapWord (p :: ps) =
      Step.gate (permMatrix (gasSwap p.1 p.2)) :: gasSwapWord ps from rfl]
    exact ⟨congrArg (· + 1) ih.1, ih.2⟩

/-- A length-m stream prefix uses exactly m neighboring pairs. -/
theorem gas_stream_pairs_length (L : ℕ) (a : Bool) (m : ℕ) (h : m < L) :
    (gasStreamPairs L a m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [gasStreamPairs, ih]

/-- Extending an initial site cycle by one site inserts precisely the last adjacent swap. -/
theorem gas_cycle_succ {L m : ℕ} (hm : m + 1 < L) (i : Fin L) :
    Fin.cycleRange (⟨m + 1,hm⟩ : Fin L) i =
      Fin.cycleRange (⟨m,by omega⟩ : Fin L) (Equiv.swap ⟨m,by omega⟩ ⟨m + 1,hm⟩ i) := by
  let : NeZero L := ⟨by omega⟩
  let p : Fin L := ⟨m,by omega⟩
  let q : Fin L := ⟨m + 1,hm⟩
  have hpq : p < q := by exact Nat.lt_succ_self _
  change q.cycleRange i = p.cycleRange (Equiv.swap p q i)
  rcases lt_trichotomy i p with h | rfl | h
  · have hiq := h.trans hpq
    rw [Equiv.swap_apply_of_ne_of_ne h.ne hiq.ne,
      Fin.cycleRange_of_lt hiq, Fin.cycleRange_of_lt h]
  · rw [Equiv.swap_apply_left, Fin.cycleRange_of_gt hpq, Fin.cycleRange_of_lt hpq]
    apply Fin.ext
    exact Fin.val_add_one_of_lt' (i := p) hm
  · rcases lt_trichotomy i q with hi | rfl | hi
    · exact (by
        change m < i.val at h
        change i.val < m + 1 at hi
        omega)
    · rw [Equiv.swap_apply_right, Fin.cycleRange_self, Fin.cycleRange_self]
    · rw [Equiv.swap_apply_of_ne_of_ne h.ne' hi.ne',
        Fin.cycleRange_of_gt hi, Fin.cycleRange_of_gt h]

/-- At every cycle-prefix output site the streamed occupation is its input site's bit. -/
theorem gas_stream_pairs_moves (L : ℕ) (a : Bool) (m : ℕ) (h : m < L)
    (b : GasWord L) (i : Fin L) :
    (gasStreamPairs L a m h).foldl (fun s p => gasSwap p.1 p.2 s) b
      (Fin.cycleRange (⟨m,h⟩ : Fin L) i,a) = b (i,a) := by
  induction m generalizing b i with
  | zero =>
    rw [Fin.cycleRange_mk_zero h]
    rfl
  | succ m ih =>
    let p : Fin L := ⟨m, by omega⟩
    let q : Fin L := ⟨m + 1, h⟩
    let e := Equiv.swap p q
    rw [gas_cycle_succ h]
    change (gasStreamPairs L a m (by omega)).foldl (fun s p => gasSwap p.1 p.2 s)
        (gasSwap (p,a) (q,a) b) (p.cycleRange (e i),a) = b (i,a)
    rw [ih]
    suffices Equiv.swap (p,a) (q,a) (e i,a) = (i,a) by
      exact congrArg b this
    by_cases h1 : i = p
    · simp [h1,e]
    by_cases h2 : i = q
    · simp [h2,e]
    have k1 : (i,a) ≠ (p,a) := fun h' => h1 (congrArg Prod.fst h')
    have k2 : (i,a) ≠ (q,a) := fun h' => h2 (congrArg Prod.fst h')
    simp [e, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne k1 k2]

/-- A complete right-moving lane transports every occupation to the cyclic successor site.
The same explicit word uses L-1 two-wire SWAPs, independent of the occupations. -/
theorem gas_stream_on_ket {L : ℕ} (hL : 0 < L) (a : Bool) (b : GasWord L) :
    let pairs := gasStreamPairs L a (L-1) (by omega)
    let out := pairs.foldl (fun s p => gasSwap p.1 p.2 s) b
    Run 1 (gasSwapWord pairs) (Ket b) = Ket out ∧
      (∀ i : Fin L, out (finRotate L i,a) = b (i,a)) ∧
      GateCount (gasSwapWord pairs) = L - 1 ∧ QueryCount (gasSwapWord pairs) = 0 := by
  dsimp only
  refine ⟨gas_swap_word_on_ket _ _, ?_, ?_⟩
  · intro i
    have hc : Fin.cycleRange (⟨L-1, by omega⟩ : Fin L) = finRotate L := by
      obtain ⟨l,rfl⟩ : ∃ l, L = l+1 := ⟨L-1,by omega⟩
      simpa [Fin.last] using Fin.cycleRange_last l
    rw [← hc]
    exact gas_stream_pairs_moves L a _ _ _ _
  · obtain ⟨hg,hq⟩ := gas_swap_word_counts (gasStreamPairs L a (L-1) (by omega))
    exact ⟨hg.trans (gas_stream_pairs_length L a _ _), hq⟩

end Qatlib.Papers.DiracLatGas13.MainResults

namespace Qatlib.Papers.DiracLatGas13.MainResults

open Qatlib.Papers.DiracLatGas13.MainResults (upsilon4)

/-- Label the source's vacuum, up, down and double-occupancy states. -/
def gasSiteLabel {L : ℕ} (i : Fin L) (b : GasWord L) : Fin 4 :=
  if b (i,false) then (if b (i,true) then 3 else 1) else (if b (i,true) then 2 else 0)

/-- The Appendix C two-wire matrix acting at one site, with all other wires untouched. -/
noncomputable def gasSiteCollide {L : ℕ} (i : Fin L) (b s B : ℂ) :
    Matrix (GasWord L) (GasWord L) ℂ := by
  classical
  exact Matrix.of fun x y =>
    if ∀ j : Fin L, j ≠ i → ∀ a : Bool, x (j,a) = y (j,a) then
      upsilon4 b s B (gasSiteLabel i x) (gasSiteLabel i y)
    else 0

/-- A local collision on a basis input has the source matrix entries at its own site,
and every wire outside this site retains its input occupation. -/
theorem gas_site_collide_basis {L : ℕ} (i : Fin L) (b s B : ℂ) (x y : GasWord L) :
    ApplyGate (gasSiteCollide i b s B) (Ket y) x =
      (if ∀ j : Fin L, j ≠ i → ∀ a : Bool, x (j,a) = y (j,a) then
        upsilon4 b s B (gasSiteLabel i x) (gasSiteLabel i y)
      else 0) := by
  classical
  rw [applyGate_eq_mulVec_ket]
  rfl

/-- Register-wide collisions use one physical two-wire operation per site. -/
noncomputable def gasCollideWord (L : ℕ) (b s B : ℂ) : Circuit (GasWord L) :=
  (List.finRange L).map (fun i => Step.gate (gasSiteCollide i b s B))

/-- The corrected finite word performs the local collisions, then the right stream on
one chirality and the inverse stream on the other. -/
noncomputable def gasTimestep (L : ℕ) (hL : 0 < L) (b s B : ℂ) : Circuit (GasWord L) :=
  gasCollideWord L b s B ++ gasSwapWord (gasStreamPairs L false (L-1) (by omega)) ++
    gasSwapWord (gasStreamPairs L true (L-1) (by omega)).reverse

/-- A list of explicit gates has its length as gate count and makes no oracle queries. -/
private theorem explicit_word_counts {I A : Type} (gate : A → Matrix I I ℂ) (xs : List A) :
    GateCount (xs.map fun x => Step.gate (gate x)) = xs.length ∧
      QueryCount (xs.map fun x => Step.gate (gate x)) = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ⟨congrArg (· + 1) ih.1, ih.2⟩

/-- The corrected stream-and-collide step uses exactly two wires per site,
one collision per site and two lists of L-1 adjacent SWAPs. The count holds
for any input occupations since the same word executes on all of them. -/
theorem gas_timestep_resources (L : ℕ) (hL : 0 < L) (b s B : ℂ) :
    Fintype.card (Fin L × Bool) = 2 * L ∧
      GateCount (gasTimestep L hL b s B) = L + (L-1) + (L-1) ∧
      QueryCount (gasTimestep L hL b s B) = 0 := by
  have hc := explicit_word_counts (fun i => gasSiteCollide i b s B) (List.finRange L)
  have hr := gas_swap_word_counts (gasStreamPairs L false (L-1) (by omega))
  have hl := gas_swap_word_counts (gasStreamPairs L true (L-1) (by omega)).reverse
  rw [List.length_finRange] at hc
  rw [gas_stream_pairs_length] at hr
  rw [List.length_reverse, gas_stream_pairs_length] at hl
  refine ⟨gas_wire_card L, ?_, ?_⟩
  · simp only [gasTimestep, gateCount_append, show GateCount (gasCollideWord L b s B) = L
      from hc.1, hr.1, hl.1]
  · simp only [gasTimestep, queryCount_append, show QueryCount (gasCollideWord L b s B) = 0
      from hc.2, hr.2, hl.2, Nat.zero_add]

/-- Reversing a physical SWAP schedule undoes the original schedule on all occupations. -/
theorem gas_swap_reverse_undo {L : ℕ} (pairs : List ((Fin L × Bool) × (Fin L × Bool)))
    (b : GasWord L) :
    pairs.reverse.foldl (fun s p => gasSwap p.1 p.2 s)
        (pairs.foldl (fun s p => gasSwap p.1 p.2 s) b) = b := by
  induction pairs generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    exact gas_swap_involutive p.1 p.2 b

/-- The reverse lane word is the actual left stream on the same cyclic sites. -/
theorem gas_reverse_stream_on_ket {L : ℕ} (hL : 0 < L) (a : Bool) (b : GasWord L) :
    let pairs := gasStreamPairs L a (L-1) (by omega)
    let out := pairs.reverse.foldl (fun s p => gasSwap p.1 p.2 s) b
    Run 1 (gasSwapWord pairs.reverse) (Ket b) = Ket out ∧
      ∀ i : Fin L, out (i,a) = b (finRotate L i,a) := by
  let pairs := gasStreamPairs L a (L-1) (by omega)
  let out := pairs.reverse.foldl (fun s p => gasSwap p.1 p.2 s) b
  change Run 1 (gasSwapWord pairs.reverse) (Ket b) = Ket out ∧ _
  refine ⟨gas_swap_word_on_ket _ _, fun i => ?_⟩
  have moved := (gas_stream_on_ket hL a out).2.1 i
  change pairs.foldl (fun s p => gasSwap p.1 p.2 s) out (finRotate L i,a) = out (i,a) at moved
  have hup : pairs.foldl (fun s p => gasSwap p.1 p.2 s) out = b := by
    simpa only [List.reverse_reverse] using gas_swap_reverse_undo pairs.reverse b
  rw [hup] at moved
  exact moved.symm

end Qatlib.Papers.DiracLatGas13.MainResults
