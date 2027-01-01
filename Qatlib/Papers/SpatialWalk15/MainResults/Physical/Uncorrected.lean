/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An infinite family of relative-phase obstructions

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- A family of graph orders where the endpoint sign cannot be
absorbed in a common phase of the encoded qubit. -/
theorem whole_period (m : ℕ) : transferTime (8*m^2) = (m:ℝ)*(2*Real.pi) := by
  have he : ((↑(8*m^2:ℕ):ℝ)/2) = (2*(m:ℝ))^2 := by push_cast; ring
  rw [transferTime,he,Real.sqrt_sq (by positivity)]
  ring

/-- On that family the common energy contributes unit phase. -/
theorem vacuum_period (m : ℕ) : phase (-1) (transferTime (8*m^2)) = 1 := by
  rw [whole_period,phase,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_ofNat]
  convert Complex.exp_nat_mul_two_pi_mul_I m using 1
  congr 1
  ring

/-- Transfer on equation (6) when the receiver omits the phase
correction, keeping the zero-energy vacuum coherent. -/
theorem bare_chain (hm : 0 < m) (α β : ℂ) :
    walk (extension (chain (ρ (8*m^2)))) (transferTime (8*m^2)) (encoded 0 α β) =
      encoded 2 α (-β) := by
  rw [encoded_evolution (chain_hermitian _),six_transfer (by positivity),
    vacuum_period,neg_smul,one_smul,map_neg,excitation_ket,smul_neg,encoded,neg_smul]

/-- For the equal superposition input the transmitted qubit and the
intended output are orthogonal for every positive m. -/
theorem bare_fidelity (hm : 0 < m) :
    ‖encoded (0 : Fin 3) (ρ 2) (ρ 2)‖ = 1 ∧
    ‖⟪encoded (2 : Fin 3) (ρ 2) (ρ 2),
      walk (extension (chain (ρ (8*m^2)))) (transferTime (8*m^2))
        (encoded 0 (ρ 2) (ρ 2))⟫_ℂ‖^2 = 0 := by
  constructor
  · apply encoded_unit
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,rho_sq]
    norm_num
  rw [bare_chain hm,encoded_inner,mul_neg,add_neg_cancel,norm_zero]
  norm_num

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
