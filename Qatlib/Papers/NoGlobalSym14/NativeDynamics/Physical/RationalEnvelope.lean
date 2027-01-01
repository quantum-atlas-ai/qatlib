/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.RationalStep
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite certificate for an all-time success bound

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Envelope

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t a b c D : ℝ}

/-- The three real coordinates used in evaluating a quadratic. -/
def apply3 (k l m : ℕ) (γ a b c : ℝ) (x : Fin 3 → ℝ) :=
  a • x + b • step k l m γ x + c • step k l m γ (step k l m γ x)

/-- Exact lift of the certificate calculation to the original graph. -/
theorem realize (h : G.IsSRGWith n k l m) (w : V) (γ a b c : ℝ) (x : Fin 3 → ℝ) :
    quad (hamiltonian G w γ) a b c (state G w x) =
      state G w (apply3 k l m γ a b c x) := by
  simp only [quad,step_state h,combine,apply3]

omit [Fintype V] in
/-- The real singleton input represents the marked ket. -/
theorem single (w : V) (D : ℝ) : state G w ![D,0,0] = (D:ℂ) • ket w := by
  ext v
  by_cases hv : v = w
  · subst v
    simp [state,embed,marked,ket_at]
  · simp [state,embed,marked,ket_at,hv]

/-- Uniform input before division by the square root of the order. -/
theorem scaled (h : G.IsSRGWith n k l m) (w : V) :
    initial V = (ρ n:ℂ) • state G w (fun _ => 1) := by
  ext v
  rw [initial_at h,PiLp.smul_apply]
  change _ = (ρ n:ℂ) * embed G w (fun _ => ((1:ℝ):ℂ)) v
  rw [uniform_embedding,Complex.ofReal_one,mul_one]

/-- Two vector equalities and one rational inequality certify a strict
upper bound for all real times and all choices of the target. -/
theorem certificate (h : G.IsSRGWith n k l m) (hn : 0 < n)
    (w : V) (t : ℝ) (a b c D : ℝ) (x z : Fin 3 → ℝ) {q : ℝ} (hD : 0 < D)
    (hx : apply3 k l m γ a b c x = ![D,0,0])
    (hz : apply3 k l m γ a b c (fun _ => 1) = z)
    (hm : mass n k x * mass n k z < n*D^2*q) :
    success G w γ t < q := by
  have hp := bound (hamiltonian_hermitian G w γ) w (state G w x)
    (state G w (fun _ => 1)) (a := a) (b := b) (c := c) (D := D)
    (by rw [realize h,hx,single]) t
  rw [realize h,hz,norm_sq h,norm_sq h] at hp
  have ht := hp.trans_lt hm
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ n*D^2)
  rw [success,scaled h w,map_smul,PiLp.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  convert ht using 1
  rw [show ∀ y : ℝ, (n:ℝ)*D^2*((ρ n)^2*y) = D^2*y by
    intro y
    rw [show (n:ℝ)*D^2*((ρ n)^2*y) = ((n:ℝ)*ρ n^2)*(D^2*y) by ring,rho_square hn,one_mul]]

end Envelope

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
