/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AdiabaticTail
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An inverse-square counterexample satisfying both relative hypotheses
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}
open Qatlib.Foundations.PureStateMath.QubitPauli Qatlib.Foundations.QueryWordCore.Circuit

/-- The actual projector error satisfies the continuous comparison
(34) with the derivatives of the constructed effective path. -/
theorem AdiabaticConditions.continuous_bound
    {hf : F.IsHermitian} {hg : G.IsHermitian}
    (h : AdiabaticConditions hf hg U₁ t M i gap) :
    ∃ K, EffectivePath F G (t/M) K ∧
      totalTrotterError (idealSweep F G t M) (splitSweep F G t M) (level hf i) ≤
        8*(pathBudget t (fun _ => G-F) (fun _ => 0) (fun _ => gap) +
          pathBudget t (deriv K) (deriv (deriv K)) (fun _ => gap)) := by
  obtain ⟨ht,hm,hl,_,_,hs,hu,hd,K,V,hk,he,hr,hi,hj,hv,hq,hx⟩ := h
  rw [← hq] at hx
  exact ⟨K,he,relative_bound hf hg ht hm continuousOn_const
    (fun s hs' => ⟨hl,(hs.2.2 s hs').2.2.2⟩) hk he hr hi hj hu hv
    (hd.discretized hm) (hx.discretized hm)⟩

/-- At one fixed short time the digital assumptions hold from
some mesh onward. On that same tail the measured projector
distance violates every proposed inverse-square bound in
samples and in the active gate count. -/
theorem spin_counterexample (hz : pauliZ.IsHermitian) (hx : pauliX.IsHermitian)
    (ht : 0 < t) (h' : t ≤ 1/256) (hl : 0 < gap) (hg : gap ≤ 1/2) (i : Fin 2) :
    ∃ U L, 2 ≤ L ∧
      (∀ M ≥ L, AdiabaticConditions hz hx U t M i gap ∧
        t^2/(16*M) ≤ spinError t M i ∧ spinError t M i ≤ t^2/(4*M)) ∧
      ∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ M ≥ N, L ≤ M ∧ M ≤ GateCount (spinProgram t M) ∧
        C/(M:ℝ)^2 < spinError t M i ∧ C/(GateCount (spinProgram t M):ℝ)^2 < spinError t M i := by
  obtain ⟨U,L,hL,hw⟩ := spin_tail hz hx ht h' hl hg i
  refine ⟨U,L,hL,fun M hm => ⟨hw M hm,spin_bounds ht h' (hL.trans hm) i⟩,?_⟩
  intro C hc N
  obtain ⟨M,hm,_,hh⟩ := spin_exceeds_gates ht h' i C hc (N+L)
  exact ⟨M,by omega,by omega,hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
