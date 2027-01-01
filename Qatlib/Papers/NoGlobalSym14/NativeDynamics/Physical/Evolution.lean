/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Realization
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Control
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Residual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# True time evolution of the signed projected modes

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Cells

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m b : ℕ} {u v w : V} {γ t E : ℝ}

open ScalarModels

/-- Embed real three-cell coordinates as complex amplitudes. -/
def amplitudes (v : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => (v j:ℂ)

/-- The real dot product gives the actual squared state norm. -/
theorem square (v : Fin 3 → ℝ) : ‖amplitudes v‖^2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(v i:ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two]

/-- Exact matrix action on arbitrary real trial states. -/
theorem action3 (H : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    op (cx H) (amplitudes v) = amplitudes (H *ᵥ v) := by
  ext i
  rw [at_vertex]
  change _ = (((H *ᵥ v) i):ℂ)
  simp only [cx,Matrix.map_apply,mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  rfl

/-- Transfer a real residual identity to the complex walk. -/
theorem residual3 {H : Matrix (Fin 3) (Fin 3) ℝ} {v d : Fin 3 → ℝ}
    {E a : ℝ} (he : H *ᵥ v - E • v = -a • d) :
    op (cx H) (amplitudes v) - (E:ℂ) • amplitudes v =
      -(a:ℂ) • amplitudes d := by
  rw [action3]
  ext i
  have e := congrArg Complex.ofReal (congrFun he i)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_neg] at e
  exact e

/-- The combined first-order Hamiltonian is Hermitian for every real
choice of parameters. -/
theorem model_hermitian (N k l m γ : ℝ) :
    (cx (model N k l m γ)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cx,model]

omit [DecidableEq V] in
/-- Physical norm of the error normal to the compressed plane. -/
theorem residual_norm (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) {s : ℝ} (hs : s^2 = 1) :
    let v := amplitudes (pair k l m s)
    ‖op (cx (model n k l m (gammaC2 k n m))) v - (level n k l m s:ℂ) • v‖ =
      strength n k m * coefficient k l m := by
  have ht := leakage (n:=n) (by omega) hk hm l
  have hu : ‖amplitudes (outside k l m)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [square,ht.2.2.1,one_pow]
  have hp : 0 < strength n k m * coefficient k l m := by
    linarith only [ht.2.2.2]
  dsimp only
  rw [residual3 (pair_residual h hk hb hm hs),norm_smul,hu,mul_one,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

omit [DecidableEq V] in
/-- The signed pair gains the projected eigenphase up to a bounded
error under the *whole* combined three-cell approximation. -/
theorem tracking (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) {s : ℝ} (hs : s^2 = 1) (ht : 0 ≤ t) :
    let v := amplitudes (pair k l m s)
    ‖walk (cx (model n k l m (gammaC2 k n m))) t v - phase (level n k l m s) t • v‖ ≤
      t * (strength n k m * coefficient k l m) :=
  approximate (model_hermitian _ _ _ _ _) ht (residual_norm h hk hb hm hs).le

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
