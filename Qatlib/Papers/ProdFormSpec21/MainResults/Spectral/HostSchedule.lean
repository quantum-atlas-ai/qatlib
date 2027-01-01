/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ParallelQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Replacing every query while counting depth and individual gates separately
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


/-- Lift every fixed host gate past the work controls and expand
each query into the specified physical schedule. -/
def expandHost (rows : List (Circuit (ParallelData W₀ m D))) :
    Circuit (PhaseData m D) → List (Circuit (ParallelData W₀ m D))
  | [] => []
  | Step.gate U::cs =>
      [[Step.gate (TensorGate (1 : Matrix (WorkBits W₀) (WorkBits W₀) ℂ) U)]] ++
        expandHost rows cs
  | Step.query::cs => rows ++ expandHost rows cs

/-- Each ordinary gate in the host remains one serial gate
and leaves the initially zero work controls untouched. -/
theorem lift_schedule (σ : Fin D ≃ (Fin N → Bool))
    (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (δ : ℝ) (w : ℕ) {U : Matrix (PhaseData m D) (PhaseData m D) ℂ}
    (hu : U ∈ unitaryGroup (PhaseData m D) ℂ) :
    Schedule σ op sites δ
      [[Step.gate (TensorGate (1 : Matrix (WorkBits w) (WorkBits w) ℂ) U)]] 1 1 := by
  have hh := tensorGate_unitary (unitaryGroup (WorkBits w) ℂ).one_mem hu
  exact ⟨fun r hr => Or.inl (by rw [List.mem_singleton.mp hr];exact le_rfl),
    rfl,by simpa using hh,rfl,rfl⟩

/-- Both the depth and individual gate count of the complete
host include the full cost of each physical power query. -/
theorem Schedule.host (h : Schedule σ op sites δ R₁ d₁ g₁)
    {cs : Circuit (PhaseData m D)} (hc : IsUnitaryCircuit cs) :
    Schedule σ op sites δ (expandHost R₁ cs)
      (GateCount cs + QueryCount cs*d₁) (GateCount cs + QueryCount cs*g₁) := by
  induction cs with
  | nil => simpa [expandHost] using schedule_nil σ op sites δ W₀ m
  | cons a cs ih =>
    cases a with
    | gate U =>
      obtain ⟨hu,hc'⟩ := (isUnitaryCircuit_gate _ _).mp hc
      rw [expandHost,gateCount_gate,queryCount_gate]
      have he := (lift_schedule σ op sites δ W₀ hu).append (ih hc')
      convert! he using 1 <;> omega
    | query =>
      have hc' := (isUnitaryCircuit_query _).mp hc
      rw [expandHost,gateCount_query,queryCount_query,add_mul,one_mul,add_mul,one_mul]
      convert! h.append (ih hc') using 1 <;> omega

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
