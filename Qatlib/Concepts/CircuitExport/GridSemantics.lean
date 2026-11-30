/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.LchsGrid
public import Qatlib.Concepts.CircuitExport.ModuleSemantics

@[expose] public section

/-! Interpret the generated Cauchy selector on each address and compress its Hadamard register. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath
open scoped Classical

/-- A selector-controlled matrix in target-first register order. -/
noncomputable def sectors {b : Nat} (f : Reg b → Operator 1) :
    Matrix (Reg 1 × Reg b) (Reg 1 × Reg b) ℂ :=
  fun row col => if row.2 = col.2 then f col.2 row.1 col.1 else 0

private theorem sectors_id (b : Nat) : sectors (fun _ : Reg b => 1) = 1 := by
  ext ⟨r,u⟩ ⟨c,v⟩
  by_cases e : u = v <;> simp [sectors, Matrix.one_apply, Prod.ext_iff, e]

private theorem sectors_mul {b : Nat} (f g : Reg b → Operator 1) :
    sectors f * sectors g = sectors (fun i => f i * g i) := by
  ext ⟨r,u⟩ ⟨c,v⟩
  by_cases e : u = v <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, sectors, mul_ite, ite_mul, e]

private abbrev basis (b : Nat) := splitRegister 1 b

private theorem place_target (b : Nat) (U : Operator 1) :
    (View.slice 0 1 (by omega : 0 + 1 ≤ 1 + b)).place U =
      inBasis (basis b) (sectors (fun _ => U)) := by
  rw [show View.slice 0 1 (by omega : 0 + 1 ≤ 1 + b) = inputView 1 b by rfl, place_input]
  congr 1
  ext ⟨r,u⟩ ⟨c,v⟩
  by_cases e : u = v <;> simp [sectors, tensorGate_apply, e]

private theorem place_selector (b : Nat) (P : Operator b) :
    (View.slice 1 b (by omega : 1 + b ≤ 1 + b)).place P =
      inBasis (basis b) (TensorGate (1 : Operator 1) P) := by
  ext r c
  let v := View.slice 1 b (by omega : 1 + b ≤ 1 + b)
  have same : (∀ i, i ∉ Set.range v → r i = c i) ↔
      (basis b r).1 = (basis b c).1 := by
    constructor
    · intro h
      funext j
      apply h (Fin.castAdd b j)
      rintro ⟨k,eq⟩
      have := congrArg Fin.val eq
      change 1 + k.val = j.val at this
      have := j.isLt
      omega
    · intro h i
      refine Fin.addCases (fun j _ => congrFun h j) (fun j outside => ?_) i
      exact (outside ⟨j,rfl⟩).elim
  change (if ∀ i, i ∉ Set.range v → r i = c i then P _ _ else 0) = _
  rw [in_basis_apply, tensorGate_apply, Matrix.one_apply]
  by_cases h : (basis b r).1 = (basis b c).1
  · simp only [ite_eq_left (same.mpr h), ite_eq_left h, one_mul]
    rfl
  · simp only [ite_eq_right (fun eq => h (same.mp eq)), ite_eq_right h, zero_mul]

/-- Test a prefix on a Boolean selector word in little-endian order. -/
def GridPrefix.active {b : Nat} (chunk : GridPrefix b) (x : Reg b) : Bool :=
  (List.finRange (b - chunk.free)).all fun i =>
    x ⟨chunk.free + i.val, by have := chunk.within; have := i.isLt; omega⟩ ==
      chunk.highBits.val.testBit i.val

private theorem active_iff {b : Nat} (chunk : GridPrefix b) (x : Reg (1 + b)) :
    chunk.active ((basis b x).2) = true ↔
      x ∘ View.slice (1 + chunk.free) (b - chunk.free) (by have := chunk.within; omega) =
        pattern chunk.highBits := by
  have wire (i : Fin (b - chunk.free)) :
      View.slice (1 + chunk.free) (b - chunk.free) (by have := chunk.within; omega : _ ≤ 1 + b) i =
        Fin.natAdd 1 ⟨chunk.free + i.val, by have := chunk.within; have := i.isLt; omega⟩ :=
    Fin.ext (Nat.add_assoc ..)
  simp only [GridPrefix.active, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const]
  constructor
  · intro h
    funext i
    simp only [Function.comp_apply, wire]
    exact h i
  · intro h i
    have atBit := congrFun h i
    simp only [Function.comp_apply, wire] at atBit
    exact atBit

/-- Restrict the typed binding environment to the one-qubit operator at a grid node. -/
noncomputable def gridOperator {nodes : Nat} (inputs : Bindings (gridSlots nodes)) (j : Fin nodes) :
    Operator 1 := gridSlot_width j ▸ inputs (gridIndex j)

private theorem cast_place {n w v : Nat} (h : w = v) (view : View n v) (u : Operator w) :
    (h.symm ▸ view : View n w).place u = view.place (h ▸ u) := by
  cases h
  rfl

private theorem grid_branch_matrix {bits nodes : Nat} (j : Fin nodes) (inputs : Bindings (gridSlots nodes)) :
    (gridBranch (bits := bits) j).matrix inputs =
      inBasis (basis bits) (sectors fun _ => gridOperator inputs j) := by
  rw [gridBranch, Circuit.matrix, cast_place, place_target]
  rfl

private theorem sector_guard {bits : Nat} (ch : GridPrefix bits) (u : Operator 1) :
    controlled (View.slice (1 + ch.free) (bits - ch.free) (by have := ch.within; omega : _ ≤ 1 + bits))
      ch.highBits (inBasis (basis bits) (sectors fun _ => u)) =
      inBasis (basis bits) (sectors fun a => if ch.active a then u else 1) := by
  ext r c
  simp only [controlled, Matrix.of_apply, ← active_iff, in_basis_apply, sectors]
  have same : r = c ↔ (basis bits r).1 = (basis bits c).1 ∧ (basis bits r).2 = (basis bits c).2 :=
    (basis bits).injective.eq_iff.symm.trans Prod.ext_iff
  by_cases sc : (basis bits r).2 = (basis bits c).2
  · rw [sc]
    cases act : ch.active (basis bits c).2 <;> simp [Matrix.one_apply, same, sc]
  · have ne : r ≠ c := fun eq => sc (congrArg (fun x => (basis bits x).2) eq)
    simp [sc, ne]

private theorem grid_node_matrix {bits nodes : Nat} (j : Fin nodes) (ch : GridPrefix bits)
    (inputs : Bindings (gridSlots nodes)) :
    (gridSelectNode j ch).matrix inputs =
      inBasis (basis bits) (sectors fun a => if ch.active a then gridOperator inputs j else 1) := by
  unfold gridSelectNode
  split
  · rename_i full
    have act (a : Reg bits) : ch.active a = true := by simp [GridPrefix.active, full]
    simp only [act, ite_true, grid_branch_matrix]
  · rw [Circuit.matrix, grid_branch_matrix, sector_guard]

/-- Node calls activated in execution order at an actual selector label. -/
def gridCalls {bits nodes : Nat} (schedule : List (Fin nodes × GridPrefix bits)) (a : Reg bits) :
    List (Fin nodes) := schedule.filterMap fun (j, chunk) => if chunk.active a then some j else none

private theorem grid_select_matrix {bits nodes : Nat} (inputs : Bindings (gridSlots nodes))
    (schedule : List (Fin nodes × GridPrefix bits)) :
    (Circuit.ofList (schedule.map fun (j, ch) => gridSelectNode j ch)).matrix inputs =
      inBasis (basis bits) (sectors fun a => matrixWord ((gridCalls schedule a).map (gridOperator inputs))) := by
  induction schedule with
  | nil => simp [Circuit.ofList, Circuit.matrix, gridCalls, matrixWord, sectors_id]
  | cons item rest ih =>
    obtain ⟨j,ch⟩ := item
    simp only [List.map_cons, Circuit.ofList, Circuit.matrix, ih, grid_node_matrix, ← map_mul, sectors_mul]
    congr 2
    funext a
    cases flag : ch.active a <;> simp [gridCalls, matrixWord, flag]

private theorem flat_adjoint {b : Nat} (P : Matrix (Reg 1 × Reg b) (Reg 1 × Reg b) ℂ) :
    (inBasis (basis b) P)ᴴ = inBasis (basis b) Pᴴ := by
  rfl

private theorem zero_basis {b : Nat} (r : Reg 1) :
    basis b (zeroLocals b r) = (r, ZeroStr b) := by
  apply Prod.ext
  · funext i
    change Fin.addCases r (fun _ : Fin b => false) (Fin.castAdd b i) = r i
    rw [Fin.addCases_left]
  · funext i
    change Fin.addCases r (fun _ : Fin b => false) (Fin.natAdd 1 i) = false
    rw [Fin.addCases_right]

private theorem empty_locals {n : Nat} (r : Reg n) : zeroLocals 0 r = r := by
  funext i
  exact Fin.addCases_left ..

private theorem prep_corner {b : Nat} (f : Reg b → Operator 1) (r c : Reg 1) :
    let prep := TensorGate (1 : Operator 1) (HadamardN b)
    (prepᴴ * sectors f * prep) (r, ZeroStr b) (c, ZeroStr b) =
      ∑ a, (1 / (2 : ℂ)^b) * f a r c := by
  dsimp only
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    tensorGate_apply, Matrix.one_apply, sectors, ite_mul, mul_ite, one_mul, zero_mul,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hadamardN_apply_zero_right]
  simp [apply_ite, mul_comm]
  apply Finset.sum_congr rfl
  intro a _
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [← h, mul_pow]
  ring

/-- Exact zero-selector block of the generated kernel, with the actual node word selected
at every Boolean address. This includes the action of overlapping or empty schedules. -/
theorem grid_kernel_word (cutoff nodes : Nat) (eps : Rat) (inputs : Bindings (gridSlots nodes))
    (r c : Reg 1) :
    let bits := selectorWidth nodes eps
    let op := (gridProgram cutoff nodes eps).matrix inputs
    op (zeroLocals bits r) (zeroLocals bits c) =
      ∑ a : Reg bits, (1 / (2 : ℂ)^bits) *
        matrixWord ((gridCalls (gridSchedule cutoff nodes bits) a).map (gridOperator inputs)) r c := by
  let bits := selectorWidth nodes eps
  let prep := View.slice 1 bits (by omega : 1 + bits ≤ 1 + bits)
  change (Circuit.ofList [Circuit.h prep, gridSelect cutoff nodes bits, (Circuit.h prep).adjoint]).matrix inputs
    (zeroLocals 0 (zeroLocals bits r)) (zeroLocals 0 (zeroLocals bits c)) = _
  simp only [empty_locals, Circuit.ofList, Circuit.matrix, one_mul, gridSelect,
    grid_select_matrix, prep, place_selector, flat_adjoint, ← map_mul]
  rw [in_basis_apply, zero_basis, zero_basis]
  exact prep_corner _ r c

/-- Executable multiplicities of the selector histogram are combinatorial evidence about
the generated wire guards. They do not depend on the operators supplied by the caller. -/
def GridDispatch (cutoff nodes : Nat) (eps : Rat) (count : Fin nodes → Nat) : Prop :=
  let bits := selectorWidth nodes eps
  let schedule := gridSchedule cutoff nodes bits
  (∀ a : Reg bits, ∃ j, gridCalls schedule a = [j]) ∧
    ∀ j : Fin nodes, (Finset.univ.filter (fun a : Reg bits => gridCalls schedule a = [j])).card = count j

/-- Validate the dispatch independently of all late-bound matrices. A successful result
carries exactly the combinatorial premise of the zero-block theorem. -/
def checkGridDispatch (cutoff nodes : Nat) (eps : Rat) (counts : Fin nodes → Nat) :
    Option (PLift (GridDispatch cutoff nodes eps counts)) := by
  unfold GridDispatch
  dsimp only
  exact if h : (∀ a : Reg (selectorWidth nodes eps), ∃ j,
      gridCalls (gridSchedule cutoff nodes (selectorWidth nodes eps)) a = [j]) ∧
        ∀ j : Fin nodes, (Finset.univ.filter (fun a : Reg (selectorWidth nodes eps) =>
          gridCalls (gridSchedule cutoff nodes (selectorWidth nodes eps)) a = [j])).card = counts j
    then some ⟨h⟩ else none

/-- For any checked address histogram, the generated zero-selector block is exactly the
histogram-weighted sum of its late-bound one-qubit operators. -/
theorem grid_kernel_block (cutoff nodes : Nat) (eps : Rat) (inputs : Bindings (gridSlots nodes))
    (count : Fin nodes → Nat) (dispatch : GridDispatch cutoff nodes eps count) (r c : Reg 1) :
    let bits := selectorWidth nodes eps
    let op := (gridProgram cutoff nodes eps).matrix inputs
    op (zeroLocals bits r) (zeroLocals bits c) =
      ∑ j : Fin nodes, ((count j : ℂ) / (2 : ℂ)^bits) * gridOperator inputs j r c := by
  let bits := selectorWidth nodes eps
  let schedule := gridSchedule cutoff nodes bits
  let weight (j : Fin nodes) := (1 / (2 : ℂ)^bits) * gridOperator inputs j r c
  have term (a : Reg bits) :
      (1 / (2 : ℂ)^bits) * matrixWord ((gridCalls schedule a).map (gridOperator inputs)) r c =
      ∑ j : Fin nodes, if gridCalls schedule a = [j] then weight j else 0 := by
    obtain ⟨j, hit⟩ := dispatch.1 a
    change gridCalls schedule a = [j] at hit
    simp [hit, weight, matrixWord]
  dsimp only
  rw [grid_kernel_word]
  change (∑ a : Reg bits, _) = _
  rw [Finset.sum_congr rfl (fun a _ => term a), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [show (Finset.univ.filter (fun a : Reg bits => gridCalls schedule a = [j])).card = count j
    from dispatch.2 j]
  dsimp [weight]
  ring

end Qatlib.Concepts.CircuitExport
