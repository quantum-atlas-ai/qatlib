/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoSegments
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoSerial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Incompatibility of the binary phase tolerance and the proposed query counts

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
open Filter
variable {C c : ℝ}


/-- For any fixed constants in (36), (38), (39) and (40), take precision bits 4n
and time one. In the prescribed serial traversal, even before charging the gates
within a step, meeting (36) and (38) forces violations of both rounded budgets.
This conclusion concerns the specified product and the energy-bias condition. -/
theorem budgets (c B : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, let a := 2^n
    let m := (2:ℕ)^(4*n)
    let ξ := 1/(2:ℝ)^(4*n)
    let ρ := Star.register (3*a)
    let g := spacing (size a)
    ∀ L : ℕ, 0 < L → 1/(L:ℝ) ≤ c*stepSizeScale (count a) 1 ξ g →
      let U := productStep (1/L) (labelledLayers (term ρ) (groups a))
      (∃! F, Effective U F (1/L)) ∧
      ∀ F, ∀ hf : Effective U F (1/L), ∀ j,
        |hf.1.eigenvalues j - 1| ≤ B*ξ →
          C*stepsScale (count a) 1 ξ g+1 < L ∧
          C*depthScale (count a) 1 ξ g+1 < (((m-1)*L:ℕ):ℝ) ∧
          ∀ r : ℕ, 0 < r → C*depthScale (count a) 1 ξ g+1 < (phaseCost m L r:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (duration_small c),
    ht.eventually (overshoot (Real.sqrt_nonneg (128*B)) hC),
    ht.eventually (eventually_ge_atTop 3)] with n hs hc ha
  let a : ℕ := 2^n
  change 3 ≤ a at ha
  change ∀ L : ℕ, 0 < L → 1/(L:ℝ) ≤ c*stepSizeScale (count a) 1
    (1/(2:ℝ)^(4*n)) (spacing (size a)) → _
  rw [← binary]
  intro L hL hd
  have hr := hs _ hd
  let ρ := Star.register (3*a)
  refine ⟨generator ρ ha (by positivity) hr,?_⟩
  intro F hf j he
  have hh := necessary ρ ha hL hr hf (hermitian_basis hf.1) j (C:=B) (by
    rw [level_top]
    exact he)
  have hv := hc L hh
  have hm : (2:ℕ)^(4*n) = a^4 := by rw [Nat.mul_comm 4,pow_mul]
  have hh' := serial_depth (by omega : 2 ≤ a) hv
  rw [hm]
  refine ⟨serial_count (by omega) hC hv,hh',fun r h => hh'.trans_le ?_⟩
  exact_mod_cast serial_cost h a L

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
