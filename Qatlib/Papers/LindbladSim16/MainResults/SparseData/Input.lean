/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.Recovery
public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.Mass
public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.Program

@[expose] public section

/-!
# Unknown sparse input with one known bound on Eq. (12)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseData

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

/-- The simulator is shared over all operators and all row and
column slot orders satisfying this common bound. No exact individual
norms or normalized states are supplied by the device. -/
structure Instance (D m d : ℕ) (S : ℝ) where
  /-- The original generator data. -/
  spec : Spec D m
  /-- One aggregate operator-norm budget, in the units of Eq. (12). -/
  bound : spec.size ≤ S
  /-- Independently ordered nonzeros for Hamiltonian rows and columns. -/
  energy : Slots d spec.ham
  /-- The corresponding slots for each jump. -/
  jumps : ∀ j, Slots d (spec.jump j)

/-- Labels separate the energy from each of the original jumps. -/
def input (ω : Instance D m d S) : Option (Fin m) → SlotDevice.Input D d
  | none => ⟨ω.spec.ham,ω.energy⟩
  | some j => ⟨ω.spec.jump j,ω.jumps j⟩

/-- The same square-root bound is used for every jump row. -/
def scale (S : ℝ) : Option (Fin m) → ℝ
  | none => S
  | some _ => Real.sqrt S

theorem scale_pos (hS : 0 < S) (j : Option (Fin m)) : 0 < scale S j := by
  cases j
  · exact hS
  · exact Real.sqrt_pos.mpr hS

theorem bound (ω : Instance D m d S) (j : Option (Fin m)) :
    ‖(input ω j).matrix‖ ≤ scale S j := by
  cases j with
  | none => exact (le_add_of_nonneg_right ω.spec.rate_nonneg).trans ω.bound
  | some j =>
    have hj := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ‖ω.spec.jump i‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hs : ‖ω.spec.jump j‖^2 ≤ S :=
      hj.trans ((le_add_of_nonneg_left (norm_nonneg ω.spec.ham)).trans ω.bound)
    exact Real.le_sqrt_of_sq_le hs

/-- The device has no dependency on the unknown input outside
the action of its charged query instructions. -/
abbrev device (v : Fin D ≃ Reg n) (m d : ℕ) (S : ℝ) (l : ℕ) :=
  SlotTerms.device v (scale S) l (input (D:=D) (m:=m) (d:=d) (S:=S))

variable (v : Fin D ≃ Reg n) (l : ℕ) (hS : 0 < S) (ω : Instance D m d S)

/-- One common list width, with all coefficients independent of ω. -/
def lists : Lists D m (count d n l) where
  energy := SlotTerms.row v (scale S) l input none ω
  hermitian := by
    rw [SlotTerms.recover v (scale S) l input none ω (scale_pos hS none) (bound ω none)]
    exact DyadicValue.hermitian _ _ ω.spec.hermitian
  jumps j := SlotTerms.row v (scale S) l input (some j) ω

/-- A common bound on all unitary-list sizes. -/
def factor (d n m : ℕ) := overhead d n + m*overhead d n ^ 2

theorem factor_nonneg (d n m : ℕ) : 0 ≤ factor d n m :=
  add_nonneg (SlotTerms.overhead_nonneg _ _) (by positivity)

theorem list_bound : (lists v l hS ω).scale ≤ factor d n m * S := by
  have he : (lists v l hS ω).h ≤ overhead d n * S :=
    SlotTerms.mass_le v (scale S) l input none ω (scale_pos hS none)
  have hj (j : Fin m) : (lists v l hS ω).c j ^ 2 ≤ overhead d n ^ 2 * S := by
    have ht : (lists v l hS ω).c j ≤ overhead d n * Real.sqrt S :=
      SlotTerms.mass_le v (scale S) l input (some j) ω (scale_pos hS _)
    exact (pow_le_pow_left₀ ((lists v l hS ω).c_nonneg j) ht 2).trans_eq
      (by rw [mul_pow,Real.sq_sqrt hS.le])
  refine (add_le_add he (Finset.sum_le_sum (s:=Finset.univ) fun j _ => hj j)).trans_eq ?_
  simp only [factor,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Qatlib.Papers.LindbladSim16.MainResults.SparseData
