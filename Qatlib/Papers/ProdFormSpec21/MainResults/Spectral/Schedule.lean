/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact depth and gate accounting for disjoint local layers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
variable {σ : Fin D ≃ (Fin N → Bool)}
variable {d₁ d₂ g₁ g₂ : ℕ}
variable {R₁ R₂ : List (Circuit (ParallelData W₀ m D))}


/-- A circuit schedule with exact depth and individual gate
count. All rows are legal local rounds or serial instructions,
all gates are unitary and the flattened word has no queries. -/
def Schedule (σ : Fin D ≃ (Fin N → Bool)) (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (δ : ℝ)
    (rows : List (Circuit (ParallelData W₀ m D))) (depth gates : ℕ) :=
  (∀ r ∈ rows, LocalRound σ op sites δ r) ∧ rows.length = depth ∧
    IsUnitaryCircuit rows.flatten ∧ QueryCount rows.flatten = 0 ∧ GateCount rows.flatten = gates

/-- Empty schedules have zero depth and cost. -/
theorem schedule_nil (σ : Fin D ≃ (Fin N → Bool))
    (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N)) (δ : ℝ) (w m : ℕ) :
    Schedule (W₀ := w) (m := m) σ op sites δ [] 0 0 := by
  simp [Schedule]

/-- Sequentially composing two schedules adds their exact
depths and gate counts. -/
theorem Schedule.append (ha : Schedule σ op sites δ R₁ d₁ g₁)
    (hb : Schedule σ op sites δ R₂ d₂ g₂) :
    Schedule σ op sites δ (R₁++R₂) (d₁+d₂) (g₁+g₂) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha
  obtain ⟨h₆,h₇,h₈,h₉,h₀⟩ := hb
  refine ⟨fun r hr => (List.mem_append.mp hr).elim (h₁ r) (h₆ r),?_⟩
  simp only [List.length_append,List.flatten_append,isUnitaryCircuit_append,
    gateCount_append,queryCount_append,h₂,h₃,h₄,h₅,h₇,h₈,h₉,h₀,add_zero,and_self]

/-- Assign one round to each operation of a serial instruction list. -/
def serialRows (word : Circuit ι) := word.map (fun x => [x])

omit [DecidableEq ι] [Fintype ι] in
/-- Serial rows execute the original word exactly. -/
theorem serial_flatten (word : Circuit ι) : (serialRows word).flatten = word := by
  induction word with
  | nil => rfl
  | cons a xs ih =>
    rw [show serialRows (a::xs) = [a]::serialRows xs from rfl,List.flatten_cons,ih]
    rfl

/-- Every serial unitary gate list without queries yields a
schedule of depth its list length. -/
theorem serial_schedule (σ : Fin D ≃ (Fin N → Bool))
    (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N)) (δ : ℝ)
    {word : Circuit (ParallelData W₀ m D)}
    (hu : IsUnitaryCircuit word) (hq : QueryCount word = 0) :
    Schedule σ op sites δ (serialRows word) word.length (GateCount word) := by
  refine ⟨?_,by simp [serialRows],by rwa [serial_flatten],by rwa [serial_flatten],
    by rw [serial_flatten]⟩
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  exact Or.inl le_rfl

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
