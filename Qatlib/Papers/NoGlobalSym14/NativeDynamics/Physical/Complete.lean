/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-cell complete-graph boundary

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Boundary

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- In the complete case, the two cells partition the vertex set. -/
theorem full_shell (h : G.IsSRGWith n k l m) (hc : k+1 = n) (w : V) :
    ket w + neighbors G w = WithLp.toLp 2 (fun _ => (1:ℂ)) := by
  have he : G.degree w = Fintype.card V - 1 := by
    rw [h.card,h.regular.degree_eq];omega
  have hv := (G.neighborFinset_eq_erase_univ w).mpr ((G.degree_eq_card_sub_one w).mp he)
  ext v
  rw [PiLp.add_apply,ket_at,neighbors_at]
  by_cases h₀ : v = w
  · subst v; simp
  have ha : G.Adj w v := by
    rw [← mem_neighborFinset,hv]
    exact Finset.mem_erase.mpr ⟨h₀,Finset.mem_univ _⟩
  simp [h₀,ha.symm]

/-- The Laplacian Hamiltonian at rate 1/n exactly exchanges the two
directions, which need not be orthogonal. -/
theorem complete_column (h : G.IsSRGWith n k l m) (hc : k+1 = n) (w : V) :
    op (generator G w (1/n)) (ket w) = -((ρ n:ℂ) • initial V) := by
  have hn : 0 < n := by omega
  have hn' : (n:ℂ) ≠ 0 := by positivity
  have hk : (k:ℂ)+1 = (n:ℂ) := by exact_mod_cast hc
  have he : (ρ n:ℂ) • initial V =
      ((1/n:ℝ):ℂ) • (ket w + neighbors G w) := by
    rw [full_shell h hc]
    ext v
    rw [PiLp.smul_apply,PiLp.smul_apply,initial_at h]
    change (ρ n:ℂ)*(ρ n:ℂ) = _ * (1:ℂ)
    rw [mul_one,← pow_two,← Complex.ofReal_pow,rho_sq]
  rw [action h,ket_at,ite_eq_left rfl,one_smul,adjacent,he,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_natCast]
  have ht : (1/(n:ℂ)) • (((k:ℂ)+1) • ket w) = ket w := by
    rw [hk,smul_smul,one_div,inv_mul_cancel₀ hn',one_smul]
  calc
    _ = (1/(n:ℂ)) • ((k:ℂ) • ket w - neighbors G w) -
        (1/(n:ℂ)) • (((k:ℂ)+1) • ket w) := by rw [ht]
    _ = _ := by module

/-- The ± combinations are the eigenstates of the generator in
the common-energy convention of Eq. (1). -/
theorem complete_modes (h : G.IsSRGWith n k l m) (hc : k+1 = n)
    (w : V) {s : ℝ} (hs : s^2 = 1) :
    op (generator G w (1/n)) (initial V + (s:ℂ) • ket w) =
      ((-s*ρ n:ℝ):ℂ) • (initial V + (s:ℂ) • ket w) := by
  have he : (s:ℂ)*(s:ℂ) = 1 := by
    rw [← pow_two,← Complex.ofReal_pow,hs,Complex.ofReal_one]
  rw [map_add,map_smul,complete_column h hc,initial_action h,
    Complex.ofReal_mul,Complex.ofReal_neg,smul_add,smul_smul (-(s:ℂ) * _),
    mul_right_comm (-(s:ℂ)),neg_mul (s:ℂ) (s:ℂ),he]
  module

/-- The complete-graph experiment reaches unit probability exactly at
the scalar stopping time, for any nonempty order including one. -/
theorem complete (h : G.IsSRGWith n k l m) (hc : k+1 = n) (w : V) :
    success G w (1/n) (stop n) = 1 := by
  have hn : 0 < n := by omega
  have h₀ : ‖op (generator G w (1/n)) (initial V) + (ρ n:ℂ) • ket w‖ ≤ 0 := by
    rw [initial_action h,neg_add_cancel,norm_zero]
  have h₁ : ‖op (generator G w (1/n)) (ket w) + (ρ n:ℂ) • initial V‖ ≤ 0 := by
    rw [complete_column h hc,neg_add_cancel,norm_zero]
  have he := oscillation (generator_hermitian h w _) (by unfold stop;positivity : 0 ≤ stop n) h₀ h₁
  rw [(peak hn).1,(peak hn).2,zero_smul,zero_add,add_zero,mul_zero] at he
  have hv := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  rw [laplacian h,hv,PiLp.smul_apply,ket_at,ite_eq_left rfl,norm_smul,
    Complex.norm_I,norm_one,one_mul,one_pow]

end Boundary

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
