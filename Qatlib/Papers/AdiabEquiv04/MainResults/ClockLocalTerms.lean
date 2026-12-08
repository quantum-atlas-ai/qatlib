/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockTermCode
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagation

@[expose] public section

/-!
# Local matrices for the full physical endpoint Hamiltonians

Each term of [AharonovEtAl2007Adiabatic], Eqs. (5) and (6), factors
as a matrix on its addressed wires and an identity on the remaining
register. The same representation applies to the diagonal penalties.
Both endpoints are reconstructed by summing their finite term lists.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Two total configurations agree on the specified computation and clock wires. -/
def AgreeOnWirePair {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (x y : TotalBasis n L) : Prop :=
  AgreeOnWires S x.1 y.1 ∧ AgreeOnWires T x.2 y.2

/-- Two total configurations agree on all spectator wires. -/
def AgreeOffWirePair {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (x y : TotalBasis n L) : Prop :=
  (∀ i ∉ S, x.1 i = y.1 i) ∧ (∀ i ∉ T, x.2 i = y.2 i)

/-- A local matrix entry vanishes on unequal spectators and depends
only on the selected wires when the spectators agree. -/
structure ClockWireLocal {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ) : Prop where
  zeroOutside : ∀ x y, ¬ AgreeOffWirePair S T x y → A x y = 0
  entryEq : ∀ x y x' y', AgreeOffWirePair S T x y → AgreeOffWirePair S T x' y' →
    AgreeOnWirePair S T x x' → AgreeOnWirePair S T y y' → A x y = A x' y'

/-- Configurations on the addressed wires only. -/
abbrev LocalClockBasis {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L)) :=
  (S → Fin 2) × (T → Fin 2)

/-- Restrict a total configuration to the addressed wires. -/
def restrictClockWires {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (x : TotalBasis n L) : LocalClockBasis S T :=
  (fun i => x.1 i, fun i => x.2 i)

/-- Insert zero on every spectator wire to obtain a total configuration. -/
def extendClockWires {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (x : LocalClockBasis S T) : TotalBasis n L :=
  (fun i => if h : i ∈ S then x.1 ⟨i, h⟩ else 0,
    fun i => if h : i ∈ T then x.2 ⟨i, h⟩ else 0)

/-- The matrix of a term on its addressed wires, using zero spectators. -/
def localClockKernel {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ) :
    Matrix (LocalClockBasis S T) (LocalClockBasis S T) ℂ :=
  fun x y => A (extendClockWires S T x) (extendClockWires S T y)

/-- A local block tensored with the identity on its spectator wires. -/
def embedClockKernel {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (B : Matrix (LocalClockBasis S T) (LocalClockBasis S T) ℂ) :
    Matrix (TotalBasis n L) (TotalBasis n L) ℂ := by
  classical
  exact fun x y =>
    if AgreeOffWirePair S T x y then B (restrictClockWires S T x) (restrictClockWires S T y) else 0

/-- The wire-local criterion gives exactly an identity on spectators
times the finite local matrix. -/
theorem ClockWireLocal.embed_kernel {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ} (h : ClockWireLocal S T A) :
    embedClockKernel S T (localClockKernel S T A) = A := by
  classical
  ext x y
  by_cases hOut : AgreeOffWirePair S T x y
  · simp only [embedClockKernel, hOut, ite_true, localClockKernel]
    symm
    apply h.entryEq x y _ _ hOut
    · constructor
      · intro i hi
        simp [extendClockWires, hi]
      · intro i hi
        simp [extendClockWires, hi]
    · constructor
      · intro i hi
        simp [extendClockWires, restrictClockWires, hi]
      · intro i hi
        simp [extendClockWires, restrictClockWires, hi]
    · constructor
      · intro i hi
        simp [extendClockWires, restrictClockWires, hi]
      · intro i hi
        simp [extendClockWires, restrictClockWires, hi]
  · rw [embedClockKernel, ite_eq_right hOut]
    exact (h.zeroOutside x y hOut).symm

/-- Subtracting two matrices on the same addressed wires preserves locality. -/
private theorem ClockWireLocal.sub {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A B : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (hA : ClockWireLocal S T A) (hB : ClockWireLocal S T B) :
    ClockWireLocal S T (A - B) := by
  constructor
  · intro x y h
    simp only [Matrix.sub_apply, hA.zeroOutside x y h, hB.zeroOutside x y h, sub_zero]
  · intro x y x' y' h hh hx hy
    simp only [Matrix.sub_apply, hA.entryEq x y x' y' h hh hx hy,
      hB.entryEq x y x' y' h hh hx hy]

/-- Adding two matrices on the same addressed wires preserves locality. -/
private theorem ClockWireLocal.add {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A B : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (hA : ClockWireLocal S T A) (hB : ClockWireLocal S T B) :
    ClockWireLocal S T (A + B) := by
  constructor
  · intro x y h
    simp only [Matrix.add_apply, hA.zeroOutside x y h, hB.zeroOutside x y h, add_zero]
  · intro x y x' y' h hh hx hy
    simp only [Matrix.add_apply, hA.entryEq x y x' y' h hh hx hy,
      hB.entryEq x y x' y' h hh hx hy]

/-- Scaling a local matrix preserves its wire support. -/
private theorem ClockWireLocal.smul {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (hA : ClockWireLocal S T A) (a : ℂ) : ClockWireLocal S T (a • A) := by
  constructor
  · intro x y h
    simp only [Matrix.smul_apply, hA.zeroOutside x y h, smul_zero]
  · intro x y x' y' h hh hx hy
    simp only [Matrix.smul_apply, hA.entryEq x y x' y' h hh hx hy]

/-- Spectator agreement is symmetric in the two configurations. -/
private theorem off_wire_pair_comm {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {x y : TotalBasis n L} (h : AgreeOffWirePair S T x y) : AgreeOffWirePair S T y x :=
  ⟨fun i hi => (h.1 i hi).symm, fun i hi => (h.2 i hi).symm⟩

/-- The adjoint of a local matrix has the same wire support. -/
private theorem ClockWireLocal.conjTranspose {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (hA : ClockWireLocal S T A) : ClockWireLocal S T Aᴴ := by
  constructor
  · intro x y h
    rw [Matrix.conjTranspose_apply, hA.zeroOutside y x (fun h' => h (off_wire_pair_comm h')), star_zero]
  · intro x y x' y' h hh hx hy
    simp only [Matrix.conjTranspose_apply,
      hA.entryEq y x y' x' (off_wire_pair_comm h) (off_wire_pair_comm hh) hy hx]

/-- On pairs with matching spectators, equality of total configurations
is equivalent to equality on the addressed wires. -/
private theorem eq_of_clock_wire_agreement {n L : ℕ}
    {S : Finset (Fin n)} {T : Finset (Fin L)} {x y : TotalBasis n L}
    (h : AgreeOffWirePair S T x y) (hOn : AgreeOnWirePair S T x y) : x = y := by
  apply Prod.ext <;> funext i
  · by_cases hi : i ∈ S
    · exact hOn.1 i hi
    · exact h.1 i hi
  · by_cases hi : i ∈ T
    · exact hOn.2 i hi
    · exact h.2 i hi

/-- A diagonal projection is local whenever its predicate only reads the
addressed wires. -/
private theorem local_basis_proj {n L : ℕ} (S : Finset (Fin n)) (T : Finset (Fin L))
    (P : TotalBasis n L → Prop) [DecidablePred P]
    (hP : ∀ x y, AgreeOnWirePair S T x y → (P x ↔ P y)) :
    ClockWireLocal S T (basisProj P) := by
  constructor
  · intro x y hout
    have hne : x ≠ y := by
      rintro rfl
      exact hout ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp [basisProj, hne]
  · intro x y x' y' ho ho' hx hy
    have hxy : x = y ↔ x' = y' := by
      constructor
      · intro h
        apply eq_of_clock_wire_agreement ho'
        constructor
        · intro i hi
          exact (hx.1 i hi).symm.trans ((congrArg (fun w : TotalBasis n L => w.1 i) h).trans
            (hy.1 i hi))
        · intro i hi
          exact (hx.2 i hi).symm.trans ((congrArg (fun w : TotalBasis n L => w.2 i) h).trans
            (hy.2 i hi))
      · intro h
        apply eq_of_clock_wire_agreement ho
        constructor
        · intro i hi
          exact (hx.1 i hi).trans ((congrArg (fun w : TotalBasis n L => w.1 i) h).trans
            (hy.1 i hi).symm)
        · intro i hi
          exact (hx.2 i hi).trans ((congrArg (fun w : TotalBasis n L => w.2 i) h).trans
            (hy.2 i hi).symm)
    simp only [basisProj, hxy, hP x x' hx]

/-- A two-qubit gate depends only on its addressed bits when the
computational spectators agree. -/
private theorem gate_entry_of_agree_off {n L : ℕ} (g : TwoQubitGate n)
    (T : Finset (Fin L)) (x y : TotalBasis n L)
    (h : AgreeOffWirePair {g.i, g.j} T x y) :
    gateMatrix g x.1 y.1 = g.W (x.1 g.i, x.1 g.j) (y.1 g.i, y.1 g.j) := by
  unfold gateMatrix
  apply ite_eq_left
  intro i hi hj
  exact h.1 i (by simp [hi, hj])

/-- The physical forward block acts only on the gate's two wires
and the specified clock neighbourhood, with an identity on spectators. -/
private theorem source_forward_local {n L : ℕ} (hL : 2 ≤ L) (g : TwoQubitGate n) (l : Fin L) :
    ClockWireLocal {g.i, g.j} (propagationClockWires l)
      (localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) (gateMatrix g)) := by
  classical
  constructor
  · intro x y hOff
    by_cases hC : ClockSpectatorsAgree l x.2 y.2
    · have hD : ¬ (∀ i : Fin n, i ≠ g.i → i ≠ g.j → x.1 i = y.1 i) := by
        intro h
        apply hOff
        constructor
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          exact h i hi.1 hi.2
        · intro i hi
          exact hC i (fun he => hi (he ▸ (by simp [propagationClockWires])))
      simp [localClockPairOp, hC, clockPairOp, gateMatrix, hD]
    · simp [localClockPairOp, hC]
  · intro x y x' y' ho ho' hx hy
    have hC : ClockSpectatorsAgree l x.2 y.2 ↔ ClockSpectatorsAgree l x'.2 y'.2 := by
      constructor
      · intro h i hi
        by_cases hT : i ∈ propagationClockWires l
        · exact (hx.2 i hT).symm.trans ((h i hi).trans (hy.2 i hT))
        · exact ho'.2 i hT
      · intro h i hi
        by_cases hT : i ∈ propagationClockWires l
        · exact (hx.2 i hT).trans ((h i hi).trans (hy.2 i hT).symm)
        · exact ho.2 i hT
    have hp := (propagation_patterns_on_wires (n := n) hL l y.2 y'.2 hy.2).1
    have hq := (propagation_patterns_on_wires (n := n) hL l x.2 x'.2 hx.2).2
    simp only [localClockPairOp, clockPairOp, hC, hp, hq,
      gate_entry_of_agree_off g _ _ _ ho, gate_entry_of_agree_off g _ _ _ ho',
      hx.1 g.i (by simp), hx.1 g.j (by simp), hy.1 g.i (by simp), hy.1 g.j (by simp)]

/-- The physical propagation term is exactly a local matrix on the two
gate wires and at most three clock wires, tensored with spectator identities. -/
theorem source_propagation_local {n L : ℕ} (hL : 2 ≤ L) (g : TwoQubitGate n) (l : Fin L) :
    ClockWireLocal {g.i, g.j} (propagationClockWires l) (sourceProp hL (gateMatrix g) l).mat := by
  let p := prevPattern n L hL l
  let q := nextPattern n L hL l
  let F := localClockPairOp l q p (gateMatrix g)
  have hp : ClockWireLocal {g.i, g.j} (propagationClockWires l) (basisProj (liftClock n L p)) :=
    local_basis_proj _ _ _ (fun x y h => (propagation_patterns_on_wires (n := n) hL l x.2 y.2 h.2).1)
  have hq : ClockWireLocal {g.i, g.j} (propagationClockWires l) (basisProj (liftClock n L q)) :=
    local_basis_proj _ _ _ (fun x y h => (propagation_patterns_on_wires (n := n) hL l x.2 y.2 h.2).2)
  have hF : ClockWireLocal {g.i, g.j} (propagationClockWires l) F := source_forward_local hL g l
  exact (((hp.add hq).sub hF).sub hF.conjTranspose)

/-- Interpret a term address as its full operator. Propagation
addresses use half of the corresponding physical propagation term. -/
def ClockTermCode.sourceMatrix {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    ClockTermCode n L → Matrix (TotalBasis n L) (TotalBasis n L) ℂ
  | .clockInit => Hclockinit n L hL
  | .input wire => basisProj (fun p : TotalBasis n L => p.1 wire = 1 ∧ p.2 ⟨0, by omega⟩ = 0)
  | .clockPenalty edge => basisProj (fun p : TotalBasis n L =>
      p.2 ⟨edge.val, by omega⟩ = 0 ∧ p.2 ⟨edge.val + 1, by omega⟩ = 1)
  | .propagation step _ _ => (1 / 2 : ℂ) • (sourceProp hL (gateMatrix (gates step)) step).mat

/-- The actual gate wire addresses used to generate the final endpoint's term list. -/
def sourceGateWires {n L : ℕ} (gates : GateSeq n) (l : Fin L) : Fin n × Fin n :=
  ((gates l).i, (gates l).j)

/-- Every generated address is local on precisely its selected wire set. -/
theorem source_term_local {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (a : ClockTermCode n L)
    (h : a ∈ ClockTermCode.initial n L ∨ a ∈ ClockTermCode.final (sourceGateWires gates)) :
    ClockWireLocal a.computationWires (a.clockWires hL) (a.sourceMatrix hL gates) := by
  cases a with
  | clockInit =>
    apply local_basis_proj
    intro x y hxy
    change x.2 ⟨0, by omega⟩ = 1 ↔ y.2 ⟨0, by omega⟩ = 1
    rw [hxy.2 _ (by simp [ClockTermCode.clockWires])]
  | input wire =>
    apply local_basis_proj
    intro x y hxy
    change (x.1 wire = 1 ∧ x.2 ⟨0, by omega⟩ = 0) ↔
      (y.1 wire = 1 ∧ y.2 ⟨0, by omega⟩ = 0)
    rw [hxy.1 _ (by simp [ClockTermCode.computationWires]),
      hxy.2 _ (by simp [ClockTermCode.clockWires])]
  | clockPenalty e =>
    apply local_basis_proj
    intro x y hxy
    change (x.2 ⟨e.val, by omega⟩ = 0 ∧ x.2 ⟨e.val + 1, by omega⟩ = 1) ↔
      (y.2 ⟨e.val, by omega⟩ = 0 ∧ y.2 ⟨e.val + 1, by omega⟩ = 1)
    rw [hxy.2 ⟨e.val, by omega⟩ (by simp [ClockTermCode.clockWires]),
      hxy.2 ⟨e.val + 1, by omega⟩ (by simp [ClockTermCode.clockWires])]
  | propagation step first second =>
    let addresses := (List.finRange L).map
      (fun a => ClockTermCode.propagation a (gates a).i (gates a).j)
    have hmem : ClockTermCode.propagation step first second ∈ addresses := by
      rcases h with ha | ha
      · simp [ClockTermCode.initial, List.mem_map] at ha
      · unfold ClockTermCode.final at ha
        rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_append.mp ha with ha | ha
          · exact ha
          · simp [List.mem_map] at ha
        · simp [List.mem_map] at ha
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    cases ha
    exact (source_propagation_local hL (gates _) _).smul (1 / 2 : ℂ)

/-- The generated initial term list sums to the actual initial operator. -/
theorem source_initial_code_sum {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    ((ClockTermCode.initial n L).map (ClockTermCode.sourceMatrix hL gates)).sum =
      (Hinit n L hL).mat := by
  simp only [ClockTermCode.initial, ClockTermCode.sourceMatrix, List.map_cons, List.map_append,
    List.sum_cons, List.sum_append, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, Function.comp_def, Hinit, Hinput, Hclock, add_assoc]

/-- The generated final term list sums to the actual final operator. -/
theorem source_final_code_sum {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    ((ClockTermCode.final (sourceGateWires (L := L) gates)).map
      (ClockTermCode.sourceMatrix hL gates)).sum = (sourceFinal n L hL gates).mat := by
  simp only [ClockTermCode.final, ClockTermCode.sourceMatrix, List.map_append,
    List.sum_append, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, Function.comp_def, sourceFinal, Hinput, Hclock, Finset.smul_sum,
    add_assoc]

/-- Both physical endpoints are sums of explicitly addressed matrices
on at most five wires each, tensored with the identity on the rest. -/
theorem source_endpoints_local_code {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let initCode := ClockTermCode.initial n L
    let finalCode := ClockTermCode.final (sourceGateWires (L := L) gates)
    let matrix := ClockTermCode.sourceMatrix hL gates
    (initCode.map matrix).sum = (Hinit n L hL).mat ∧
      (finalCode.map matrix).sum = (sourceFinal n L hL gates).mat ∧
      ∀ a ∈ initCode ++ finalCode,
        a.computationWires.card + (a.clockWires hL).card ≤ 5 ∧
          embedClockKernel a.computationWires (a.clockWires hL)
            (localClockKernel a.computationWires (a.clockWires hL) (matrix a)) = matrix a := by
  intro initCode finalCode matrix
  refine ⟨source_initial_code_sum hL gates, source_final_code_sum hL gates, ?_⟩
  intro a ha
  exact ⟨a.wire_count_le_five hL, (source_term_local hL gates a (List.mem_append.mp ha)).embed_kernel⟩

/-- The full source path is the affine combination of the decoded endpoint
descriptions, so it uses the same finite collection of local terms. -/
theorem source_path_code_formula {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    let matrix := ClockTermCode.sourceMatrix hL gates
    (sourcePath n L hL gates s).mat =
      ((1 - s : ℝ) : ℂ) • ((ClockTermCode.initial n L).map matrix).sum +
        (s : ℂ) • ((ClockTermCode.final (sourceGateWires (L := L) gates)).map matrix).sum := by
  intro matrix
  unfold sourcePath Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
  rw [source_initial_code_sum hL gates, source_final_code_sum hL gates]

end Qatlib.Papers.AdiabEquiv04.MainResults
