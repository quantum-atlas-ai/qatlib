/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.GroupSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent execution of all repeated passes in the same encoding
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


/-- The encoded program applies the same controlled ordered
product previously used for the measured phase estimate. -/
theorem pass_action (δ : ℝ) (hs : Supported op sites gs.flatten)
    (hd : DisjointGroups sites W₀ gs) (v : QState (PhaseData m D)) :
    Run 1 (passRows W₀ m op δ gs).flatten (encodeFlag Finset.univ v) =
      encodeFlag Finset.univ (ApplyGate (flagged m (productStep δ (labelledLayers op gs))) v) := by
  induction gs with
  | nil => simp [passRows,labelledLayers,grouped,productStep,flagged_one]
  | cons us gs ih =>
    rw [List.flatten_cons] at hs
    have hu : Supported op sites us := hs.restrict fun _ h => List.mem_append.mpr (.inl h)
    have hv : Supported op sites gs.flatten := hs.restrict fun _ h => List.mem_append.mpr (.inr h)
    obtain ⟨hl,hp⟩ := hd us List.mem_cons_self
    have hh := ih hv (fun _ h => hd _ (List.mem_cons_of_mem _ h))
    rw [passRows,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,run_append,
      hh,slot_run,(assigned_slots hl).2,← disjoint_exponential hu hp,labelled_cons]
    have he : productStep δ ((us.map op).sum :: labelledLayers op gs) =
        HamiltonianEvolution (us.map op).sum δ * productStep δ (labelledLayers op gs) := rfl
    rw [he,flagged_mul,applyGate_mul]

/-- Serial repetition of an already scheduled collection of rows. -/
def repeatRows (rows : List (Circuit ι)) : ℕ → List (Circuit ι)
  | 0 => []
  | n+1 => rows ++ repeatRows rows n

/-- Repeating the same pass adds its depth and gate count once
per physical repetition. -/
theorem Schedule.repeat (h : Schedule σ op sites δ R₁ d₁ g₁) (L : ℕ) :
    Schedule σ op sites δ (repeatRows R₁ L) (L*d₁) (L*g₁) := by
  induction L with
  | zero => simpa only [repeatRows,zero_mul] using schedule_nil σ op sites δ W₀ m
  | succ L ih =>
    rw [repeatRows,add_mul,one_mul,add_mul,one_mul,add_comm _ d₁,add_comm _ g₁]
    exact h.append ih

/-- All physical repetitions use one encoding. No copying or
measurement is performed between successive product segments. -/
theorem repeat_action (δ : ℝ) (hs : Supported op sites gs.flatten)
    (hd : DisjointGroups sites W₀ gs) (L : ℕ) (v : QState (PhaseData m D)) :
    Run 1 (repeatRows (passRows W₀ m op δ gs) L).flatten (encodeFlag Finset.univ v) =
      encodeFlag Finset.univ
        (ApplyGate (flagged m (productStep δ (labelledLayers op gs) ^ L)) v) := by
  induction L generalizing v with
  | zero => simp [repeatRows,flagged_one]
  | succ L ih =>
    rw [repeatRows,List.flatten_append,run_append,pass_action δ hs hd,ih,
      pow_succ,flagged_mul,applyGate_mul]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
