/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GrpJuntaTest15.MainResults.BlockOracle
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryPhaseOracle

@[expose] public section

/-!
# Negative weights for Boolean group testing

Theorem 2.4 of [AmbainisBelovsRegevDeWolf2015] uses the general adversary
bound. For the lower-bound direction, the Boolean response-register query
has an idle sector and a sign sector. This realizes a restricted instance
of the paper's block oracle without assuming arbitrary blocks are Boolean
queries.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical Matrix.Norms.L2Operator ENNReal

namespace Qatlib.Papers.GrpJuntaTest15.MainResults

open Qatlib.Papers.GrpJuntaTest15.MainResults.SourceModel
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-- A Boolean oracle in the answer-character basis has an identity workspace
block on the idle answer label and a signed identity block on the other label. -/
def booleanResponseOracle {n : ℕ} {W : Type} (bits : Fin n → Fin 2) [DecidableEq W] :
    Matrix ((Fin n × Fin 2) × W) ((Fin n × Fin 2) × W) ℂ :=
  blockOracle fun p => (if bits p.1 = 1 ∧ p.2 = 1 then (-1 : ℂ) else 1) • 1

/-- The Boolean response blocks implement the two Fourier characters of
the negative adversary query model, with the workspace left unchanged. -/
theorem boolean_response_oracle_eq_phase {n : ℕ} {W : Type} [DecidableEq W]
    (bits : Fin n → Fin 2) :
    booleanResponseOracle (W := W) bits = phaseOracle bits := by
  ext ⟨⟨i, a⟩, w⟩ ⟨⟨j, b⟩, v⟩
  by_cases hij : (i, a) = (j, b)
  · have hi : i = j := congrArg Prod.fst hij
    have ha : a = b := congrArg Prod.snd hij
    subst j
    subst b
    by_cases hw : w = v
    · subst v
      have hb : bits i = 0 ∨ bits i = 1 := by omega
      have hacc : a = 0 ∨ a = 1 := by omega
      rcases hb with h | h <;> rcases hacc with ha | ha <;>
        simp [booleanResponseOracle, blockOracle, phaseOracle, Matrix.one_apply, h, ha]
      rw [show (2 * (Real.pi : ℂ) * Complex.I * 2⁻¹) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I]
    · simp [booleanResponseOracle, blockOracle, phaseOracle, Matrix.one_apply, hw]
  · simp [booleanResponseOracle, blockOracle, phaseOracle, hij]

/-- A unitary circuit deciding a Boolean promise with probability at least
`2/3` under Boolean response-block queries obeys both the signed spectral
witness bound and the optimized adversary bound. The promise is indexed by
`X`, so the success hypothesis is imposed only on promised inputs. -/
theorem boolean_block_query_lower_bound (n : ℕ) (X W : Type)
    [Fintype X] [DecidableEq X] [Fintype W]
    (bits : X → Fin n → Fin 2) (yes : X → Bool) (Γ : Matrix X X ℂ)
    (C : Circuit ((Fin n × Fin 2) × W)) (ψ : QState ((Fin n × Fin 2) × W))
    (out : Bool → Matrix ((Fin n × Fin 2) × W) ((Fin n × Fin 2) × W) ℂ)
    (hΓ : Γ.IsHermitian) (hz : ∀ x y, yes x = yes y → Γ x y = 0)
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ) (hout : IsPovm out)
    (hsolve : ∀ x, (2 : ℝ) / 3 ≤
      povmProb out (yes x) (Run (booleanResponseOracle (bits x)) C ψ)) :
    (1 - 2 * Real.sqrt ((1 / 3) * (1 - 1 / 3))) * ‖Γ‖ ≤
      2 * (QueryCount C) * maxFilterNorm bits Γ ∧
    ENNReal.ofReal ((1 - 2 * Real.sqrt ((1 / 3) * (1 - 1 / 3))) / 2) *
      advPmValue bits yes ≤ ((QueryCount C : ℕ) : ℝ≥0∞) := by
  have hrun : IsBoundedErrorRun bits yes C ψ out (1 / 3) := by
    refine ⟨hC, hψ, hout, by norm_num, by norm_num, fun x => ?_⟩
    rw [← boolean_response_oracle_eq_phase (bits x)]
    convert hsolve x using 1
    norm_num
  exact (stageA_general_adversary_clause16_full_endpoint_v2
    2 n X W Bool bits yes Γ C ψ out (1 / 3) hΓ hz hrun).2.2 (by decide)

end Qatlib.Papers.GrpJuntaTest15.MainResults
