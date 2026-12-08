/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# The six-state particles and geometrical clock of the source lattice

[AharonovEtAl2007Adiabatic], §§4.1–4.3, defines an array with one row
per computational qubit and one column per round plus the last output
column. The two active phases each carry one computational bit.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The four phases of a lattice site, with the computational degrees of freedom erased. -/
inductive Phase
  | unborn
  | first
  | second
  | dead
  deriving DecidableEq

/-- The six internal basis states of one physical particle. -/
inductive Particle
  | unborn
  | up
  | down
  | doubleUp
  | doubleDown
  | dead
  deriving DecidableEq

/-- Enumerate all physical basis states of one site. -/
instance : Fintype Particle where
  elems := {.unborn, .up, .down, .doubleUp, .doubleDown, .dead}
  complete p := by cases p <;> decide

/-- The physical site alphabet has the six states specified in §4.2. -/
theorem particle_card : Fintype.card Particle = 6 := by decide

/-- Erase the logical bit of one basis state. -/
def Particle.phase : Particle → Phase
  | .unborn => .unborn
  | .up | .down => .first
  | .doubleUp | .doubleDown => .second
  | .dead => .dead

/-- Place a bit in a physical active phase, using the prescribed spin states. -/
def Particle.withBit (phase : Phase) (bit : Fin 2) : Particle :=
  match phase with
  | .unborn => .unborn
  | .first => if bit = 0 then .up else .down
  | .second => if bit = 0 then .doubleUp else .doubleDown
  | .dead => .dead

/-- Supplying a logical bit leaves the shape of that site unchanged. -/
theorem particle_phase_with_bit (phase : Phase) (bit : Fin 2) :
    (Particle.withBit phase bit).phase = phase := by
  cases phase with
  | unborn | dead => rfl
  | first | second => by_cases hb : bit = 0 <;> simp [Particle.withBit, Particle.phase, hb]

/-- Zero-based row and column indices for the n by (R+1) source lattice. -/
abbrev Site (n R : ℕ) := Fin n × Fin (R + 1)

/-- The source uses n particles in every round column, including the output column. -/
theorem site_card (n R : ℕ) : Fintype.card (Site n R) = n * (R + 1) := by
  simp [Site]

/-- A physical product basis word specifies a six-state basis vector at every site. -/
abbrev Basis (n R : ℕ) := Site n R → Particle

/-- A shape specifies only the phase of every physical site. -/
abbrev Shape (n R : ℕ) := Site n R → Phase

/-- The shape of a physical product basis word. -/
def shapeOf {n R : ℕ} (word : Basis n R) : Shape n R := fun site => (word site).phase

/-- A computational degree of freedom is present in either active phase. -/
def Phase.Active (phase : Phase) : Prop := phase = .first ∨ phase = .second

/-- The down stage changes the first k rows in column r to their second phase. -/
def downShape {n R : ℕ} (r k : ℕ) : Shape n R := fun site =>
  if site.2.val < r then .dead
  else if site.2.val = r then
    if site.1.val < k then .second else .first
  else .unborn

/-- The up stage moves the bottom k rows one column to the right. -/
def upShape {n R : ℕ} (r k : ℕ) : Shape n R := fun site =>
  if site.2.val < r then .dead
  else if site.2.val = r then
    if site.1.val < n - k then .second else .dead
  else if site.2.val = r + 1 then
    if site.1.val < n - k then .unborn else .first
  else .unborn

/-- The legal shapes are the two source stages and the final first-phase column. -/
inductive LegalShape {n R : ℕ} : Shape n R → Prop
  | downward (r k : ℕ) (hr : r < R) (hk : k ≤ n) : LegalShape (downShape r k)
  | upward (r k : ℕ) (hr : r < R) (hk : 1 ≤ k) (hkn : k < n) : LegalShape (upShape r k)
  | terminal : LegalShape (downShape R 0)

/-- Each legal shape places exactly one active particle in each row. -/
theorem legal_row_active {n R : ℕ} {shape : Shape n R}
    (h : LegalShape shape) (row : Fin n) :
    ∃ col : Fin (R + 1), (shape (row, col)).Active ∧
      ∀ other : Fin (R + 1), (shape (row, other)).Active → other = col := by
  cases h with
  | downward r k hr hk =>
    refine ⟨⟨r, by omega⟩, ?_, ?_⟩
    · by_cases hh : row.val < k <;> simp [downShape, Phase.Active, hh]
    · intro other ho
      apply Fin.ext
      by_contra he
      by_cases hh : other.val < r <;> simp [downShape, Phase.Active, hh, he] at ho
  | upward r k hr hk hkn =>
    by_cases hu : row.val < n - k
    · refine ⟨⟨r, by omega⟩, by simp [upShape, Phase.Active, hu], ?_⟩
      intro other ho
      apply Fin.ext
      by_contra he
      by_cases hh : other.val < r <;> simp [upShape, Phase.Active, hh, he, hu] at ho
    · refine ⟨⟨r + 1, by omega⟩, ?_, ?_⟩
      · have h₀ : ¬ r + 1 < r := by omega
        simp [upShape, Phase.Active, hu, h₀]
      · intro other ho
        apply Fin.ext
        by_contra he
        by_cases hh : other.val < r
        · simp [upShape, Phase.Active, hh] at ho
        · by_cases he' : other.val = r <;> simp [upShape, Phase.Active, hh, he', he, hu] at ho
  | terminal =>
    refine ⟨⟨R, by omega⟩, by simp [downShape, Phase.Active], ?_⟩
    intro other ho
    apply Fin.ext
    by_contra he
    change other.val ≠ R at he
    have hh : other.val < R := by omega
    simp [downShape, Phase.Active, hh] at ho

/-- Put the logical register into the active particles of a prescribed shape. -/
def placeBits {n R : ℕ} (shape : Shape n R) (bits : Fin n → Fin 2) : Basis n R :=
  fun site => Particle.withBit (shape site) (bits site.1)

/-- Placing the logical bits leaves the prescribed shape unchanged. -/
theorem shape_place_bits {n R : ℕ} (shape : Shape n R) (bits : Fin n → Fin 2) :
    shapeOf (placeBits shape bits) = shape := by
  funext site
  exact particle_phase_with_bit (shape site) (bits site.1)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
