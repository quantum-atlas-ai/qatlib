/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ZeroControls

/-!
# Two implementations of a phase on the zero input

The controls here test a logical register of n qubits. In each program
the last flag is a separate bit, which is read and restored after the
phase pulse. The X gates on the data implement the zero-address
convention in Eq. (208) of [GluzaEtAl2024ImagDBrak].
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ZeroPrograms

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open ZeroControls

variable {a b u t : Fin N}
variable {R : Type} [Fintype R] [DecidableEq R]

/-- The desired phase on all-zero data, extended by identity on all other sites. -/
def markZero (cs : List (Fin N)) (θ : ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  Matrix.diagonal fun x => if zeroAddress cs x then Complex.exp ((θ:ℂ)*Complex.I) else 1

section Fresh

variable {cs : FreshControls.Tail N}

/-- A zero-address phase with a fresh flag for every AND. -/
def freshPulse (a b t : Fin N) (cs : FreshControls.Tail N)
    (θ : ℝ) (bits : Reg (cs.length+1)) : Trace N :=
  wrap (FreshControls.inputs a b cs) (FreshPrograms.pulse a b t cs θ bits)

/-- Costs and the ordered readout of the entire fresh-flag phase trace. -/
theorem fresh_cost (hd : FreshControls.Distinct a b t cs) (θ : ℝ)
    (bits : Reg (cs.length+1)) :
    let w := freshPulse a b t cs θ bits
    Costs w (4*(FreshControls.inputs a b cs).length-1)
      (3*cs.length+6+(if bits 0 then 1 else 0)+
        FreshControls.corrections (FreshPrograms.tailBits bits) cs.length) (cs.length+1) 1 ∧
    phases w = [(t,θ)] ∧ (records w).map Prod.fst = t :: (cs.map Prod.snd).reverse ∧
    (records w).map Prod.snd = List.ofFn bits := by
  dsimp only [freshPulse]
  refine ⟨wrap_cost _ (FreshPrograms.exact_cost hd (.mcp θ (bits 0)) _),?_⟩
  rw [(wrap_labels _ _).1, (wrap_labels _ _).2]
  have h := FreshPrograms.pulse_trace a b t cs θ (bits 0) (FreshPrograms.tailBits bits)
  exact ⟨h.1, h.2.1, FreshPrograms.pulse_record a b t cs θ bits⟩

/-- On a basis input the only logical effect is a phase at the zero address. -/
theorem fresh_basis (hd : FreshControls.Distinct a b t cs) (θ : ℝ)
    (bits : Reg (cs.length+1)) (x : Reg N) (hx : FreshControls.Clean cs x) (ht : x t = false) :
    Acts (freshPulse a b t cs θ bits) (.mcp θ (bits 0)) t (cs.length+1) x
      (zeroAddress (FreshControls.inputs a b cs) x) := by
  obtain ⟨hn,htn,hcn⟩ := fresh_layout hd
  apply wrap_basis hn
  refine FreshControls.chain_basis hd (.mcp θ (bits 0)) (FreshPrograms.tailBits bits) _ ?_ ?_
  · intro p hp
    simp [complement,hcn p hp,hx p hp]
  · simp [Ready,complement,htn,ht]

/-- The all-zero phase acts on any entangled input with the flags initially zero. -/
theorem fresh_reference (hd : FreshControls.Distinct a b t cs) (θ : ℝ)
    (bits : Reg (cs.length+1)) (ψ : QState (Reg N × R))
    (hx : ∀ x r, ψ (x,r) ≠ 0 → FreshControls.Clean cs x ∧ x t = false) :
    ApplyGate (effect (freshPulse a b t cs θ bits) ⊗ₖ (1 : Matrix R R ℂ)) ψ =
      scale (cs.length+1) •
        ApplyGate (markZero (FreshControls.inputs a b cs) θ ⊗ₖ (1 : Matrix R R ℂ)) ψ := by
  unfold markZero
  rw [← ideal_phase θ (bits 0) t]
  exact on_reference (independent (fresh_layout hd).2.1) ψ fun x r h =>
    fresh_basis hd θ bits x (hx x r h).1 (hx x r h).2

/-- Summing all fresh-flag outcomes gives unit probability. -/
theorem fresh_total (hd : FreshControls.Distinct a b t cs) (θ : ℝ)
    {ψ : QState (Reg N × R)} (hψ : Normalized ψ)
    (hx : ∀ x r, ψ (x,r) ≠ 0 → FreshControls.Clean cs x ∧ x t = false) :
    (∑ bits, ∑ z, ‖ApplyGate (effect (freshPulse a b t cs θ bits) ⊗ₖ
        (1 : Matrix R R ℂ)) ψ z‖^2) = 1 :=
  mass_total _ _ (fun bits => .mcp θ (bits 0)) (independent (fresh_layout hd).2.1)
    hψ fun bits x r h => fresh_basis hd θ bits x (hx x r h).1 (hx x r h).2

end Fresh

section Borrowed

variable {cs : List (Fin N)}

/-- A zero-address phase borrowing controls and using two actual clean flags. -/
def borrowedPulse (a b u t : Fin N) (cs : List (Fin N)) (θ : ℝ) (bits : Reg 2) : Trace N :=
  wrap (a :: b :: cs) (ConditionalPulse.pulse a b u t cs θ bits)

/-- Costs and the exact two readout locations of the wrapped borrowed-control trace. -/
theorem borrowed_cost (hd : ConditionalControls.Distinct a b u t cs) (hne : cs ≠ [])
    (θ : ℝ) (bits : Reg 2) :
    let w := borrowedPulse a b u t cs θ bits
    Costs w (8*(a :: b :: cs).length-13)
      (6*cs.length+3+(if bits 0 then 1 else 0)+(if bits 1 then 1 else 0)) 2 1 ∧
    phases w = [(t,θ)] ∧ records w = [(t,bits 0),(u,bits 1)] := by
  dsimp only [borrowedPulse]
  refine ⟨wrap_cost _ (ConditionalPulse.pulse_cost hd hne θ bits),?_⟩
  rw [(wrap_labels _ _).1, (wrap_labels _ _).2]
  exact ConditionalPulse.pulse_trace a b u t cs θ bits

/-- The borrowed control bits may be arbitrary, including on branches where
they fail to be conditionally clean. -/
theorem borrowed_basis (hd : ConditionalControls.Distinct a b u t cs) (hne : cs ≠ [])
    (θ : ℝ) (bits : Reg 2) (x : Reg N) (hx : x u = false) (ht : x t = false) :
    Acts (borrowedPulse a b u t cs θ bits) (.mcp θ (bits 0)) t 2 x
      (zeroAddress (a :: b :: cs) x) := by
  obtain ⟨hu,hd'⟩ := List.nodup_cons.mp hd
  obtain ⟨htn,hn⟩ := List.nodup_cons.mp hd'
  have hun : u ∉ a :: b :: cs := fun he => hu (List.mem_cons_of_mem _ he)
  apply wrap_basis hn
  refine ConditionalControls.circuit_basis hd hne (.mcp θ (bits 0)) (bits 1) _ ?_ ?_
  · rw [complement, ite_eq_right hun, hx]
  · rw [Ready, complement, ite_eq_right htn, ht]

private theorem target_outside (hd : ConditionalControls.Distinct a b u t cs) :
    t ∉ a :: b :: cs := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1

/-- Arbitrary entanglement is preserved by the conditional construction too. -/
theorem borrowed_reference (hd : ConditionalControls.Distinct a b u t cs) (hne : cs ≠ [])
    (θ : ℝ) (bits : Reg 2) (ψ : QState (Reg N × R))
    (hx : ∀ x r, ψ (x,r) ≠ 0 → x u = false ∧ x t = false) :
    ApplyGate (effect (borrowedPulse a b u t cs θ bits) ⊗ₖ (1 : Matrix R R ℂ)) ψ =
      scale 2 • ApplyGate (markZero (a :: b :: cs) θ ⊗ₖ (1 : Matrix R R ℂ)) ψ := by
  unfold markZero
  rw [← ideal_phase θ (bits 0) t]
  exact on_reference (independent (target_outside hd)) ψ fun x r h =>
    borrowed_basis hd hne θ bits x (hx x r h).1 (hx x r h).2

/-- The four measured branches of the borrowed-control program are exhaustive. -/
theorem borrowed_total (hd : ConditionalControls.Distinct a b u t cs) (hne : cs ≠ [])
    (θ : ℝ) {ψ : QState (Reg N × R)} (hψ : Normalized ψ)
    (hx : ∀ x r, ψ (x,r) ≠ 0 → x u = false ∧ x t = false) :
    (∑ bits, ∑ z, ‖ApplyGate (effect (borrowedPulse a b u t cs θ bits) ⊗ₖ
        (1 : Matrix R R ℂ)) ψ z‖^2) = 1 :=
  mass_total 2 _ (fun bits => .mcp θ (bits 0)) (independent (target_outside hd))
    hψ fun bits x r h => borrowed_basis hd hne θ bits x (hx x r h).1 (hx x r h).2

end Borrowed

end Qatlib.Papers.ImagDBrak24.MainResults.ZeroPrograms
