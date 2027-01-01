/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoSupports
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoData
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Locality
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Four layers on distinct supports with opposite central rotations

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- The central bit flip in this register. -/
def pulse (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) := OneSite.place ρ 0 pauliX

/-- Sign and magnitude of a central rotation in a bank. -/
def half (b : Bool) : ℝ := if b then -(1/2) else 1/2

/-- One triple term includes a genuine three-spectator contribution. -/
def drive (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b : Bool) (u : Triple a) :=
  half b • pulse ρ - data (fun i => tap b u (word ρ i))

/-- One quarter of the central Z operator. -/
def field (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :=
  data (fun i => Star.sign ρ i / 4)

/-- The contribution from a single active leaf. -/
def bias (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (j : Fin (size a)) (i : Fin D) : ℝ :=
  if word ρ i j then weight j else 0

/-- Include the second field and constant term at the first leaf only. -/
def correction (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (j : Fin (size a)) (i : Fin D) : ℝ :=
  if j.val=0 then 1/2 + Star.sign ρ i/4 else 0

/-- Last layer, including the distinct one-leaf offsets. -/
def trim (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (j : Fin (size a)) :=
  data (correction ρ j - bias ρ j)

/-- The actual, ungrouped Hamiltonian terms. -/
def term (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) : Tag a → Matrix (Fin D) (Fin D) ℂ
  | .inl (b,u) => drive ρ b u
  | .inr none => field ρ
  | .inr (some j) => trim ρ j

/-- The list of terms in a triple layer. -/
def row (a : ℕ) (b : Bool) : List (Tag a) :=
  (Finset.univ : Finset (Triple a)).toList.map fun p => .inl (b,p)

/-- The list of terms in the final diagonal layer. -/
def edge (a : ℕ) : List (Tag a) :=
  (Finset.univ : Finset (Fin (size a))).toList.map fun j => .inr (some j)

/-- Exact order in the formula, with four internally commuting layers. -/
def groups (a : ℕ) : List (List (Tag a)) :=
  [row a false,[.inr none],row a true,edge a]

/-- The field really is the one-site operator, in the same bit convention as the pulses. -/
theorem field_eq (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    field ρ = (1/4:ℝ) • OneSite.place ρ 0 pauliZ := by
  rw [OneSite.bitSign]
  change data _ = (1/4:ℝ) • data (Star.sign ρ)
  rw [← map_smul]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  ring

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
