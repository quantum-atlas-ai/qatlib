/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticFail05.MainResults.IndependentBit
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent sites and the clause driver

The local terms of Eqs. (11)–(13) in [FarhiGoldstoneGutmannNagaj2008]
are matrices on the full register. A clause contributes one minus-state
projector per listed site. Nonnegative weights can also encode sites
absent from every clause. The uniform vector is a ground state in all
of these cases, with no uniqueness needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : ℕ}

/-- Register state with a common single-site factor. -/
def productState (n : ℕ) (v : QState Bool) : QState (Reg n) :=
  fun x => ∏ i, v (x i)

/-- The uniform vector is the tensor product of plus states. -/
theorem plus_product (n : ℕ) : productState n Plus = Uniform (Reg n) := by
  funext x
  rw [← applyGate_hadamardN_ket_zero]
  change _ = (HadamardN n *ᵥ Ket (ZeroStr n)) x
  simp [productState, hadamardN_mulVec_ket_zero, Plus, hadamard_apply_false]

private theorem product_update (i : Fin n) (x : Reg n) (b : Bool) (v : QState Bool) :
    productState n v (Function.update x i b) =
    (∏ j ∈ Finset.univ.erase i, v (x j)) * v b := by
  unfold productState
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Local action in tensor coordinates, valid even when some factors vanish. -/
theorem wire_product (i : Fin n) (A : Matrix Bool Bool ℂ) (v : QState Bool) (x : Reg n) :
    (wireGate n i A *ᵥ productState n v) x =
      (∏ j ∈ Finset.univ.erase i, v (x j)) * (A *ᵥ v) (x i) := by
  let e : Bool → Reg n := Function.update x i
  have he : Function.Injective e := by
    intro b c h
    simpa [e] using congrFun h i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective e he
  · intro y hy
    rw [wireGate_apply]
    split
    next h =>
      apply False.elim (hy ⟨y i, ?_⟩)
      funext j
      by_cases hj : j = i
      · simp [hj, e]
      · simpa [hj, e] using h j hj
    next => simp
  · intro b
    have h : ∀ j : Fin n, j ≠ i → x j = e b j :=
      fun j hj => (Function.update_of_ne hj b x).symm
    rw [wireGate_apply, ite_eq_left h, show e b = Function.update x i b from rfl,
      Function.update_self, product_update]
    ring

/-- A sum of local projectors weighted by the number or weight of clauses. -/
def weightedDriver (d : Fin n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ i, (d i:ℂ) • wireGate n i IndependentBit.fieldBit

private theorem site_x (i : Fin n) :
    wireGate n i IndependentBit.fieldBit = (1/2:ℂ) • (1 - wireGate n i PauliX) := by
  have he : wireGate n i IndependentBit.fieldBit =
      (1/2:ℂ) • (wireGate n i 1 - wireGate n i PauliX) := by
    ext x y
    simp only [wireGate_apply, IndependentBit.fieldBit, Matrix.smul_apply, Matrix.sub_apply]
    split <;> simp
  rwa [wireGate_one] at he

/-- The Pauli form of the driver, including Eq. (12) at unit weights. -/
theorem driver_pauli (d : Fin n → ℝ) :
    weightedDriver d = ∑ i, ((d i:ℂ)/2) • (1 - wireGate n i PauliX) := by
  unfold weightedDriver
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [site_x, smul_smul, mul_one_div]

private theorem site_pos (i : Fin n) :
    (wireGate n i IndependentBit.fieldBit).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (wireGate n i IndependentBit.fieldBit)
  rwa [wireGate_conjTranspose, IndependentBit.field_projection.1.eq, wireGate_mul,
    IndependentBit.field_projection.2] at h

private theorem site_zero (i : Fin n) :
    wireGate n i IndependentBit.fieldBit *ᵥ Uniform (Reg n) = 0 := by
  have hz : IndependentBit.fieldBit *ᵥ Plus = 0 := by
    funext b
    cases b <;> simp [IndependentBit.fieldBit, Matrix.mulVec, dotProduct, PauliX, permMatrix,
      Plus, hadamard_apply_false, Matrix.one_apply]
  funext x
  rw [← plus_product, wire_product, hz]
  simp

/-- Nonnegative site weights give a positive semidefinite driver
with the normalized uniform state in its kernel. -/
theorem driver_ground {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (weightedDriver d).PosSemidef ∧ Normalized (Uniform (Reg n)) ∧
    weightedDriver d *ᵥ Uniform (Reg n) = 0 := by
  constructor
  · refine posSemidef_sum _ fun i _ => (site_pos i).smul ?_
    simp [Complex.nonneg_iff, hd i]
  · refine ⟨normalized_uniform Fintype.card_pos, ?_⟩
    simp [weightedDriver, Matrix.sum_mulVec, Matrix.smul_mulVec, site_zero]

variable {m : ℕ}

/-- The three-site clause sum in Eq. (13), with the same wire allowed to
participate in more than one clause. -/
def clauseDriver (sites : Fin m → Fin 3 → Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ c, (1/2:ℂ) • ∑ j, (1 - wireGate n (sites c j) PauliX)

/-- Multiplicities of the sites in the list of clauses. -/
def occurrences (sites : Fin m → Fin 3 → Fin n) (i : Fin n) : ℕ :=
  ∑ c, ∑ j, if sites c j = i then 1 else 0

/-- Grouping the clause terms by wire recovers the weighted driver. -/
theorem clause_by_site (sites : Fin m → Fin 3 → Fin n) :
    clauseDriver sites = weightedDriver (fun i => occurrences sites i) := by
  simp only [weightedDriver, occurrences, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm, clauseDriver]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [apply_ite (Complex.ofReal), ite_smul, site_x]

/-- The original clause construction admits the uniform ground state,
including when one or more sites occur zero times. -/
theorem clause_ground (sites : Fin m → Fin 3 → Fin n) :
    (clauseDriver sites).PosSemidef ∧ Normalized (Uniform (Reg n)) ∧
    clauseDriver sites *ᵥ Uniform (Reg n) = 0 := by
  rw [clause_by_site]
  exact driver_ground fun i => Nat.cast_nonneg _

end Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister
