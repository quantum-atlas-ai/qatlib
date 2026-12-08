/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

@[expose] public section

/-!
# Logical bits in the active particles of one geometrical shape

For [AharonovEtAl2007Adiabatic], §4.3, the shape determines the
physical location of each logical qubit. The product basis of each
legal shape is equivalent to the computational basis on the rows.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Read the bit carried by an active particle, with a default on the two inert states. -/
def Particle.bit : Particle → Fin 2
  | .down | .doubleDown => 1
  | _ => 0

/-- The physical basis state is determined by its phase and bit. -/
theorem particle_with_phase_bit (p : Particle) : Particle.withBit p.phase p.bit = p := by
  cases p <;> rfl

/-- In either active phase the bit read from the stored state is the original bit. -/
theorem particle_bit_with_bit {phase : Phase} (h : phase.Active) (bit : Fin 2) :
    (Particle.withBit phase bit).bit = bit := by
  rcases h with rfl | rfl
  all_goals
    by_cases h0 : bit = 0
    · subst bit
      rfl
    · rw [Fin.eq_one_of_ne_zero bit h0]
      rfl

/-- An inert site's basis state depends on its phase alone. -/
private theorem with_bit_inert {phase : Phase} (h : ¬ phase.Active) (a b : Fin 2) :
    Particle.withBit phase a = Particle.withBit phase b := by
  cases phase with
  | unborn | dead => rfl
  | first => exact (h (Or.inl rfl)).elim
  | second => exact (h (Or.inr rfl)).elim

/-- The physically active column for a given logical row. -/
def activeColumn {n R : ℕ} {shape : Shape n R} (h : LegalShape shape) (row : Fin n) : Fin (R + 1) :=
  Classical.choose (legal_row_active h row)

/-- The chosen column is active and is the only active one in its row. -/
theorem active_column_spec {n R : ℕ} {shape : Shape n R} (h : LegalShape shape) (row : Fin n) :
    (shape (row, activeColumn h row)).Active ∧
      ∀ col : Fin (R + 1), (shape (row, col)).Active → col = activeColumn h row :=
  Classical.choose_spec (legal_row_active h row)

/-- The physical product words with a legal shape are exactly the logical row basis. -/
def shapeFiberEquiv {n R : ℕ} {shape : Shape n R} (h : LegalShape shape) :
    (Fin n → Fin 2) ≃ {word : Basis n R // shapeOf word = shape} where
  toFun bits := ⟨placeBits shape bits, shape_place_bits shape bits⟩
  invFun word row := (word.val (row, activeColumn h row)).bit
  left_inv bits := by
    funext row
    exact particle_bit_with_bit (active_column_spec h row).1 (bits row)
  right_inv word := by
    apply Subtype.ext
    funext site
    rcases site with ⟨row, col⟩
    let read := (word.val (row, activeColumn h row)).bit
    change Particle.withBit (shape (row, col)) read = word.val (row, col)
    have hp : (word.val (row, col)).phase = shape (row, col) := congrFun word.prop (row, col)
    rw [← particle_with_phase_bit (word.val (row, col)), hp]
    by_cases ha : (shape (row, col)).Active
    · have hcol := (active_column_spec h row).2 col ha
      subst col
      rfl
    · exact with_bit_inert ha _ _

/-- The physical computational sector of each legal shape has exactly (2^n) basis states. -/
theorem shape_fiber_card {n R : ℕ} {shape : Shape n R} (h : LegalShape shape) :
    Fintype.card {word : Basis n R // shapeOf word = shape} = 2 ^ n := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr (shapeFiberEquiv h).symm

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
