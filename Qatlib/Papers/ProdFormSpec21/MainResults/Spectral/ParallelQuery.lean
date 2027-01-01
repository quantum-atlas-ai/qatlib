/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PassAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The repeated power query with explicit clean-control preparation and erasure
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


/-- A complete implementation of one flagged power query.
The common flag is distributed once and cleaned after all L
segments, with each CNOT charged as its own round. -/
def queryRows (w m : ℕ) (op : τ → Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (gs : List (List τ)) (L : ℕ) :=
  serialRows (copyWord m D (copyIndices w).reverse) ++
    repeatRows (passRows w m op δ gs) L ++ serialRows (copyWord m D (copyIndices w))

/-- A CNOT list of length k uses k gates in k rounds. -/
theorem copy_schedule (σ : Fin D ≃ (Fin N → Bool))
    (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (m : ℕ) (δ : ℝ) (js : List (Fin W₀)) :
    Schedule σ op sites δ (serialRows (copyWord m D js)) js.length js.length := by
  obtain ⟨hu,hg,hq⟩ := copy_cost m D js
  have hh := serial_schedule σ op sites δ hu hq
  rwa [hg,show (copyWord m D js).length = js.length by simp [copyWord]] at hh

/-- Exact depth and size for one full query including work bits. -/
theorem query_schedule (m : ℕ) (δ : ℝ) (L : ℕ)
    (hs : Supported op sites gs.flatten)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hx : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (hd : DisjointGroups sites W₀ gs) :
    Schedule σ op sites δ (queryRows W₀ m op δ gs L)
      (2*W₀+L*gs.length) (2*W₀+L*gs.flatten.length) := by
  have ha := copy_schedule σ op sites m δ (copyIndices W₀).reverse
  have hb := (pass_schedule m δ hs hl hx hd).repeat L
  have hc := copy_schedule σ op sites m δ (copyIndices W₀)
  have he : (copyIndices W₀).length = W₀ := by simp [copyIndices]
  rw [List.length_reverse,he] at ha
  rw [he] at hc
  rw [show 2*W₀+L*gs.length = W₀+L*gs.length+W₀ by omega,
    show 2*W₀+L*gs.flatten.length = W₀+L*gs.flatten.length+W₀ by omega]
  exact (ha.append hb).append hc

/-- The physical controlled query implements the required
power on the entire input space and returns all work bits to zero. -/
theorem query_action (δ : ℝ) (hs : Supported op sites gs.flatten)
    (hd : DisjointGroups sites W₀ gs) (L : ℕ) (v : QState (PhaseData m D)) :
    Run 1 (queryRows W₀ m op δ gs L).flatten (encodeFlag ∅ v) =
      encodeFlag ∅ (ApplyGate (flagged m (productStep δ (labelledLayers op gs) ^ L)) v) := by
  rw [queryRows,List.flatten_append,List.flatten_append,serial_flatten,serial_flatten,
    run_append,run_append,copy_all,repeat_action δ hs hd,clear_all]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
