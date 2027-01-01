/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.GateColumns
import Mathlib.Data.List.FinRange

/-!
# Four controlled-Z slots for the even Ising ring

The circuit implementing Eqs. (59) and (60) of [GroundDBrak24] has
two controlled-Z gates per edge. We reorder the diagonal bond blocks
into the two matchings of the cycle. Each matching admits a parallel
schedule using two CZ slots. The resulting list contains exactly the
original gate occurrences, including all the one-qubit changes of basis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.IsingSlots

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open BondProgram BondEmbedding BondEdges BondCZ PauliBond PauliFactors
open SegmentProgram ZField DiagonalIsing CzSlots GateColumns

variable {n m : ℕ}

/-- Seven actual instructions in the translated ZZ circuit. The basis
changes surrounding the two controlled gates are retained. -/
def stages (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) : List (Fin m → Instruction n) :=
  let basis := fun i => Instruction.localGate (E i).b Hadamard
  let c := fun i => Instruction.controlledZ (E i).a (E i).b
  let r := fun i => Instruction.localGate (E i).b (HamiltonianEvolution PauliZ (J i * t))
  show List (Fin m → Instruction n) from [basis, c, basis, r, basis, c, basis]

/-- Each occurrence of the source bond has one row of the gate table. -/
def block (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (i : Fin m) : List (Instruction n) :=
  translate (zzWord (E i).a (E i).b (J i * t))

/-- A complete bond realizes the diagonal interaction, including its signed duration. -/
theorem block_action (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    program (block E J t i) = HamiltonianEvolution (interaction (E i) (J i)) t := by
  obtain ⟨hl,_,_,he⟩ := zz_execution (E i).distinct (J i * t)
  rw [block, (translate_spec hl).2.1, he, pair_tensor, interaction, scaled_evolution]

/-- Any two complete diagonal interaction blocks commute, even on adjacent bonds. -/
theorem blocks_commute (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (i j : Fin m) :
    Commute (program (block E J t i)) (program (block E J t j)) := by
  rw [block_action, block_action]
  exact (((interactions_commute (E i) (E j) (J i) (J j)).smul_left
    (-Complex.I * (t:ℂ))).smul_right (-Complex.I * (t:ℂ))).exp

/-- Run the seven positions of all rows in a matching in parallel. -/
def sweep (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (xs : List (Fin m)) :
    List (List (Instruction n)) :=
  columns xs (stages E J t)

private theorem stage_support (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    ∀ f ∈ stages E J t, wires (f i) ⊆ {(E i).a,(E i).b} := by
  simp [stages, wires]

/-- Within a matching, the gate table has the same operator and exact
occurrences as the original translated gates for those edges. -/
theorem sweep_spec (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (xs : List (Fin m))
    (hx : xs.Pairwise fun i j => (E i).Apart (E j)) :
    Schedules (sweep E J t xs) (xs.flatMap (block E J t)) := by
  change Schedules (columns xs (stages E J t)) (rows xs (stages E J t))
  apply by_columns
  · apply hx.imp
    intro i j hij f hf g hg
    have hd : Disjoint ({(E i).a,(E i).b} : Finset _) {(E j).a, (E j).b} := by
      obtain ⟨haa,hab,hba,hbb⟩ := hij
      simp [haa.symm,hab.symm,hba.symm,hbb.symm]
    exact hd.mono (stage_support E J t i _ hf) (stage_support E J t j _ hg)
  · intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    exact (translate_spec (zz_execution (E i).distinct (J i * t)).1).1 g hi

private theorem local_count (xs : List (Fin m)) (w : Fin m → Fin n)
    (U : Fin m → BondMatrices.Qubit) :
    czCount (xs.map fun i => Instruction.localGate (w i) (U i)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- A sweep uses at most two CZ slots. This includes the empty matching. -/
theorem sweep_depth (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) (xs : List (Fin m)) :
    depth (sweep E J t xs) ≤ 2 := by
  have hh := local_count xs (fun i => (E i).b) (fun _ => Hadamard)
  have hr := local_count xs (fun i => (E i).b)
    (fun i => HamiltonianEvolution PauliZ (J i * t))
  simp only [depth, sweep, columns, stages, List.map_cons, List.map_nil, List.countP_cons,
    List.countP_nil, hh, hr, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
  split_ifs <;> decide

private theorem tr_flatten (ws : List (List (ReflectionGate n))) :
    translate ws.flatten = (ws.map translate).flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatten_cons, translate_append, ih, List.map_cons, List.flatten_cons]

/-- Original chronological order of the translated pair portion of Eq. (59). -/
theorem pair_order (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) :
    translate (pairWord E J t) = (List.finRange m).reverse.flatMap (block E J t) := by
  rw [pairWord, ordered, List.ofFn_eq_map, ← List.map_reverse, tr_flatten,
    List.map_map, List.flatMap_def]
  rfl

/-- First matching of the source, which is even under zero-based indexing. -/
def first (i : Fin n) : Bool := decide (i.val % 2 = 0)

/-- The orders inside each of the two matchings retain the original chronology. -/
def matching (n : ℕ) (takeFirst : Bool) : List (Fin n) :=
  (List.finRange n).reverse.filter (fun i => if takeFirst then first i else !first i)

/-- Same-parity edges on the even ring are disjoint, including the wrap edge. -/
theorem matching_apart (hn : 2 ≤ n) (he : Even n) (takeFirst : Bool) :
    (matching n takeFirst).Pairwise fun i j => (ringEdge hn i).Apart (ringEdge hn j) := by
  have hne : (List.finRange n).reverse.Pairwise (fun i j => i ≠ j) :=
    (List.nodup_finRange n).reverse.imp fun h => h.symm
  unfold matching
  apply (hne.filter _).imp_of_mem
  intro i j hi hj hij
  have hpar : i.val % 2 = j.val % 2 := by
    have hi' := (List.mem_filter.mp hi).2
    have hj' := (List.mem_filter.mp hj).2
    cases takeFirst <;> simp [first] at hi' hj' <;> omega
  obtain ⟨m,hm⟩ := he
  simp only [ringEdge, Edge.Apart, ne_eq, Fin.ext_iff]
  split_ifs <;> simp <;> omega

/-- Group the translated ZZ blocks into an odd and an even sweep. -/
def bondSlots (hn : 2 ≤ n) (J : Fin n → ℝ) (t : ℝ) : List (List (Instruction n)) :=
  sweep (ringEdge hn) J t (matching n true) ++ sweep (ringEdge hn) J t (matching n false)

/-- The two sweeps are a schedule for the original ring pair program. -/
theorem bond_schedule (hn : 2 ≤ n) (he : Even n) (J : Fin n → ℝ) (t : ℝ) :
    Schedules (bondSlots hn J t) (translate (pairWord (ringEdge hn) J t)) := by
  let E := ringEdge hn
  have h := (sweep_spec E J t _ (matching_apart hn he true)).append
    (sweep_spec E J t _ (matching_apart hn he false))
  have hp : (matching n true ++ matching n false).Perm (List.finRange n).reverse :=
    List.filter_append_perm first _
  have hf := hp.flatMap_right (block E J t)
  have hm := reorder _ hp (blocks_commute E J t)
  rw [List.flatMap_append, ← pair_order] at hf hm
  exact ⟨(pair_execution E J t).cz.1, h.parallel, h.perm.trans hf, h.action.trans hm⟩

/-- Put each field pulse in its own single-gate slot. -/
def localSlots (gs : List (Instruction n)) : List (List (Instruction n)) :=
  gs.map fun g => [g]

private theorem local_flatten (gs : List (Instruction n)) : (localSlots gs).flatten = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [localSlots, List.map_cons, List.flatten_cons]; exact congrArg (g :: ·) ih

private theorem serial_schedule {gs : List (Instruction n)} (hl : ∀ g ∈ gs, Legal g) :
    Schedules (localSlots gs) gs := by
  refine ⟨hl, ?_, ?_, ?_⟩
  · simp [localSlots, Parallel]
  · rw [local_flatten]
  · rw [local_flatten]

private theorem serial_depth (gs : List (Instruction n)) : depth (localSlots gs) = czCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold depth localSlots at ih ⊢
    cases g <;> simp [czCount, ih]

/-- A full schedule of the actual circuit of Eq. (59). All field pulses
are retained and are charged only as single-qubit operations. -/
def ringSlots (hn : 2 ≤ n) (B J : Fin n → ℝ) (t : ℝ) : List (List (Instruction n)) :=
  bondSlots hn J t ++ localSlots (translate ((fieldPulses B t).map emit))

/-- The complete schedule uses only disjoint slots. It preserves the
multiset and operator of the literal circuit without any gate cancellation. -/
theorem ring_schedule (hn : 2 ≤ n) (he : Even n) (B J : Fin n → ℝ) (t : ℝ) :
    Schedules (ringSlots hn B J t) (translate (isingWord (ringEdge hn) B J t)) := by
  rw [isingWord, translate_append]
  exact (bond_schedule hn he J t).append (serial_schedule (field_execution B t).cz.1)

/-- The normalized count is two and the minimum controlled-Z depth of
this gate list is four. The field layer has zero CZ depth. -/
theorem ring_exact_depth (hn : 2 ≤ n) (he : Even n) (B J : Fin n → ℝ) (t : ℝ) :
    let ss := ringSlots hn B J t
    czCount ss.flatten = 2*n ∧ czCount ss.flatten / n = 2 ∧ depth ss = 4 ∧
    program ss.flatten = HamiltonianEvolution (generator (ringEdge hn) B J) t ∧
    ∀ tt, Schedules tt (translate (isingWord (ringEdge hn) B J t)) → depth ss ≤ depth tt := by
  intro ss
  have hs := ring_schedule hn he B J t
  obtain ⟨hc,hr,hm⟩ := ring_ising_cz hn B J t
  have hd : depth ss = 4 := by
    refine le_antisymm ?_ (ring_min_depth hn B J t _ hs)
    unfold ss ringSlots bondSlots
    rw [depth_append, depth_append, serial_depth, (field_execution B t).cz.2.1, Nat.add_zero]
    exact Nat.add_le_add (sweep_depth _ _ _ _) (sweep_depth _ _ _ _)
  have hp := count_perm hs.perm
  exact ⟨hp.trans hc, (congrArg (· / n) hp).trans hr, hd, hs.action.trans hm,
    fun tt ht => hd.le.trans (ring_min_depth hn B J t tt ht)⟩

/-- Both matchings attain their two-slot upper bound on every even ring,
independently of the coupling angles. -/
theorem matching_depths (hn : 2 ≤ n) (he : Even n) (J : Fin n → ℝ) (t : ℝ) :
    depth (sweep (ringEdge hn) J t (matching n true)) = 2 ∧
    depth (sweep (ringEdge hn) J t (matching n false)) = 2 := by
  have hd : depth (ringSlots hn (fun _ => 0) J t) = 4 :=
    (ring_exact_depth hn he (fun _ => 0) J t).2.2.1
  rw [ringSlots, bondSlots, depth_append, depth_append, serial_depth,
    (field_execution _ _).cz.2.1] at hd
  have ho := sweep_depth (ringEdge hn) J t (matching n true)
  have hv := sweep_depth (ringEdge hn) J t (matching n false)
  omega

end Qatlib.Papers.GroundDBrak24.MainResults.IsingSlots
