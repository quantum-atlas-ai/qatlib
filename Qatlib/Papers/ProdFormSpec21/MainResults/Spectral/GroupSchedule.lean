/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A complete pass of disjoint controlled local gates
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


/-- A complete pass of disjoint local rounds, in the actual
chronological order of the controlled layer product. -/
def passRows (w m : ℕ) (op : τ → Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :
    List (List τ) → List (Circuit (ParallelData w m D))
  | [] => []
  | us::gs => passRows w m op δ gs ++ [slotWord op m δ (assignSlots w us)]

/-- An assigned group consumes exactly one round and exactly
one physical controlled exponential per listed term. -/
theorem group_schedule (m : ℕ) (δ : ℝ) (hs : Supported op sites us)
    (hl : ∀ a ∈ us, (op a).IsHermitian)
    (hx : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (hu : us.length ≤ W₀) (hd : us.Pairwise (fun a b => Disjoint (sites a) (sites b))) :
    Schedule σ op sites δ [slotWord op m δ (assignSlots W₀ us)] 1 us.length := by
  have he := (assigned_slots hu).2
  have hh : ∀ a ∈ (assignSlots W₀ us).map Prod.snd, (op a).IsHermitian := by rwa [he]
  obtain ⟨hw,hg,hq⟩ := slot_cost m δ hh
  have hh' : (assignSlots W₀ us).length = us.length := by
    simpa using congrArg List.length he
  refine ⟨?_,rfl,?_,?_,?_⟩
  · intro r hr
    rw [List.mem_singleton.mp hr]
    exact assigned_round m δ hs hx hu hd
  · simpa using hw
  · simpa using hq
  simpa using hg.trans hh'

/-- Exact execution cost of an entire parallel pass.
No bound on the total number of terms is hidden in the depth. -/
theorem pass_schedule (m : ℕ) (δ : ℝ) (hs : Supported op sites gs.flatten)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hx : ∀ a ∈ gs.flatten, LocalOn σ (sites a) (op a))
    (hd : DisjointGroups sites W₀ gs) :
    Schedule σ op sites δ (passRows W₀ m op δ gs) gs.length gs.flatten.length := by
  induction gs with
  | nil => exact schedule_nil _ _ _ _ _ _
  | cons us gs ih =>
    rw [List.flatten_cons] at hs hl hx
    have hu : ∀ a ∈ us, a ∈ us++gs.flatten := fun _ h => List.mem_append.mpr (.inl h)
    have hv : ∀ a ∈ gs.flatten, a ∈ us++gs.flatten := fun _ h => List.mem_append.mpr (.inr h)
    have h₁ := ih (hs.restrict hv) (fun a h => hl a (hv a h))
      (fun a h => hx a (hv a h)) (fun _ h => hd _ (List.mem_cons_of_mem _ h))
    have h₂ := group_schedule m δ (hs.restrict hu)
      (fun a h => hl a (hu a h)) (fun a h => hx a (hu a h))
      (hd us List.mem_cons_self).1 (hd us List.mem_cons_self).2
    rw [passRows,List.length_cons,List.flatten_cons,List.length_append,add_comm us.length]
    exact h₁.append h₂

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
