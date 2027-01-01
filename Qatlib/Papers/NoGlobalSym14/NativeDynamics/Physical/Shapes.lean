/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LowModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized eigenvector shapes on the original graph

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- The root location controls the coefficient multiplying the uniform
state in the exact eigenvector. -/
theorem coefficient_error (hn : 65536 ≤ n) (hq : |q| = 1) (hs : 1/2 < |s|)
    (he : |s-q| ≤ 56*ρ n) : |(1+small n)/s - q| ≤ 114*ρ n := by
  obtain ⟨hp,_,ha,ha'⟩ := small_bounds hn
  have hq' : q^2 = 1 := (sq_abs q).symm.trans (by rw [hq,one_pow])
  have hs' : s ≠ 0 := abs_pos.mp (by linarith)
  have eq : (1+small n)/s - q = (small n-q*(s-q))/s := by
    field_simp
    linarith only [hq']
  rw [eq,abs_div,div_le_iff₀ (by linarith)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,hq,one_mul,abs_of_pos ha]
  linarith only [ha',he,mul_le_mul_of_nonneg_left hs.le hp.le]

/-- Unnormalized asymptotic target column. -/
def guide (w : V) (q : ℝ) := ket w - (q:ℂ) • initial V

/-- The uniform estimate comes from one neighbor correction and two
real scalar errors. It holds on any graph with the given parameters. -/
theorem shape (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (hq : |q| = 1)
    (hs : 1/2 < |s|) (hs' : |s| < 2) (he : |s-q| ≤ 56*ρ n) :
    ‖candidate G w n k m s - guide w q‖ ≤ 2*ρ k + 118*ρ n := by
  have hp := (small_bounds hn).1
  have hg := gain_bound h hk hb hm
  have hx : |gain n k m*(ρ n*s)| ≤ 4*ρ n := by
    rw [abs_mul,abs_mul,abs_of_nonneg hg.1,abs_of_pos hp]
    exact (mul_le_mul hg.2.1 (mul_le_mul_of_nonneg_left hs'.le hp.le)
      (mul_nonneg hp.le (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
  have eq : candidate G w n k m s - guide w q =
      (partner G w n k m - ket w - ((gain n k m*(ρ n*s):ℝ):ℂ) • ket w) -
        (((1+small n)/s-q:ℝ):ℂ) • initial V := by
    rw [candidate,guide,Complex.ofReal_sub]
    module
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,ket_norm,initial_norm h (by omega),mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [partner_close h hk hb hm w,hx,coefficient_error hn hq hs he]

/-- The inner product with the marked ket reads one vertex. -/
theorem read_at (w : V) (v : EuclideanSpace ℂ V) : ⟪ket w,v⟫_ℂ = v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp [ket_at,mul_ite]

/-- Norm of the asymptotic shape including the finite input overlap. -/
theorem guide_sq (h : G.IsSRGWith n k l m) (hn : 0 < n) (w : V) (hq : |q| = 1) :
    ‖guide w q‖^2 = 2 - 2*q*ρ n := by
  rw [guide,norm_sub_sq (𝕜:=ℂ),ket_norm,norm_smul,initial_norm h hn,
    Complex.norm_real,Real.norm_eq_abs,hq,RCLike.re_to_complex,inner_smul_right,
    read_at,initial_at h,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- Both sign choices have norm approaching the square root of two. -/
theorem guide_bound (h : G.IsSRGWith n k l m) (hn : 0 < n) (w : V) (hq : |q| = 1) :
    |‖guide w q‖ - Real.sqrt 2| ≤ 2*ρ n := by
  have he : |‖guide w q‖^2-(Real.sqrt 2)^2| = 2*ρ n := by
    rw [guide_sq h hn w hq,Real.sq_sqrt (by norm_num),sub_right_comm,sub_self,
      zero_sub,abs_neg,abs_mul,abs_mul,hq,abs_of_pos (rho_pos hn)]
    norm_num
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖guide w q‖ + Real.sqrt 2)] at he
  refine le_trans ?_ he.le
  exact le_mul_of_one_le_left (abs_nonneg _)
    (le_add_of_nonneg_of_le (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)))

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
