/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SlotControl
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.FlagCopies
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Simultaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Assigning an individual control to each pulse of a simultaneous group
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


/-- Each label receives one different work bit, in matrix
product order. Only groups fitting the width will be used. -/
def assignSlots (w : ℕ) (us : List τ) :=
  ((copyIndices w).take us.length).zip us

/-- With enough slots the assignment preserves every label
with its multiplicity and never reuses a slot in one round. -/
theorem assigned_slots (hu : us.length ≤ W₀) :
    ((assignSlots W₀ us).map Prod.fst).Nodup ∧
    (assignSlots W₀ us).map Prod.snd = us := by
  have hl : ((copyIndices W₀).take us.length).length = us.length := by
    simp [copyIndices,Nat.min_eq_left hu]
  rw [assignSlots,List.map_fst_zip hl.le,List.map_snd_zip hl.ge]
  exact ⟨(Finset.nodup_toList _).sublist (List.take_sublist _ _),rfl⟩

/-- A simultaneous group of individual controlled exponentials.
The circuit list is in execution order, the reverse of the
assigned matrix multiplication order. -/
def slotWord (op : τ → Matrix (Fin D) (Fin D) ℂ) (m : ℕ) (δ : ℝ) :
    List (Fin W₀ × τ) → Circuit (ParallelData W₀ m D)
  | [] => []
  | (j,a)::qs => slotWord op m δ qs ++ [Step.gate
      (slotGate m j (HamiltonianEvolution (op a) δ))]

/-- Each operation in a group is a unitary, with the individual
exponentials retained in the actual gate count. -/
theorem slot_cost (m : ℕ) (δ : ℝ) {qs : List (Fin W₀ × τ)}
    (hl : ∀ a ∈ qs.map Prod.snd, (op a).IsHermitian) :
    IsUnitaryCircuit (slotWord op m δ qs) ∧
    GateCount (slotWord op m δ qs) = qs.length ∧ QueryCount (slotWord op m δ qs) = 0 := by
  induction qs with
  | nil => simp [slotWord]
  | cons ja qs ih =>
    obtain ⟨j,a⟩ := ja
    rw [List.map_cons] at hl
    obtain ⟨hu,hg,hq⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have hh := slot_unitary m j (hamiltonianEvolution_unitary (hl a List.mem_cons_self) δ)
    simp [slotWord,hu,hg,hq,hh,gateCount_append,queryCount_append]

/-- The full coherent flag encoding implements the ordered product
of all labelled terms on arbitrary entangled input states. -/
theorem slot_run (op : τ → Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (qs : List (Fin W₀ × τ)) (v : QState (PhaseData m D)) :
    Run 1 (slotWord op m δ qs) (encodeFlag Finset.univ v) =
      encodeFlag Finset.univ
        (ApplyGate (flagged m (productStep δ ((qs.map Prod.snd).map op))) v) := by
  induction qs with
  | nil => simp [slotWord,productStep,flagged_one]
  | cons ja qs ih =>
    obtain ⟨j,a⟩ := ja
    rw [slotWord,run_append,ih,run_gate,run_nil,slot_action,List.map_cons,List.map_cons]
    dsimp only
    rw [show productStep δ (op a::(qs.map Prod.snd).map op) =
      HamiltonianEvolution (op a) δ * productStep δ ((qs.map Prod.snd).map op) from rfl,
      flagged_mul,applyGate_mul]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
