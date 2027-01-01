/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoMinimal
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoTotal
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoCommute
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-layer, bounded-term hypotheses for the spectral counterexample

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
open PhaseCircuit


/-- Simultaneous physical and spectral facts. The specified decompositions have simple
spectrum and pairwise distinct minimal supports, with no redundant linear combination.
No bound on the sum of incident norms at the centre is assumed. -/
theorem facts (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a) :
    let H := ((groups a).flatten.map (term ρ)).sum
    (groups a).length = 4 ∧ (groups a).flatten.length = 2*a^3+1+size a ∧
    ((groups a).flatten.map wires).Nodup ∧ LinearIndependent ℂ (term ρ) ∧
    (∀ w, (wires w).card ≤ 4 ∧ (∀ S, LocalOn ρ S (term ρ w) ↔ wires w ⊆ S) ∧
      (term ρ w).IsHermitian ∧ (term ρ w).IsSymm ∧ ‖term ρ w‖ ≤ 1) ∧
    (∀ g ∈ groups a, CommutingTerms (term ρ) g) ∧
    ‖H‖ = 1 ∧ Energies H (basis D) (level ρ) ∧ Function.Injective (level ρ) ∧
    level ρ (top ρ) = 1 ∧ EnergyGap (level ρ) {top ρ} (1/(4*(count a:ℝ))) ∧
    ∀ i, Cancels (labelledLayers (term ρ) (groups a)) (basis D i) := by
  dsimp only
  rw [assembled ρ ha,← gap_eq]
  exact ⟨(term_count a).1,(term_count a).2,(once a).2.1,independent ρ,
    fun w => ⟨arity w,fun _ => minimal,physical ρ w⟩,internal ρ,normalized ρ,spectrum _,
    simple ρ,level_top ρ,isolated ρ,all_cancel ρ ha⟩

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
