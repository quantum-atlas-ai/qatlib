/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedExclusion
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedSpectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical eigenstates at the packed-clique resonance

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The amplitude sum is injective on each isolated band in the whole
Hilbert space, with no restriction to normalized colors. -/
theorem packed_detected (hm : 0 < m) (hr : ρ m ≤ 1/16) (hv : v.1 ≠ i)
    (hg : 1 ≤ γ) (ha : |a| ≤ ρ m) (hb : 0 < b) (hc : b ≤ 1/8) :
    Detected (generator_hermitian (packed i v) γ) ⊤ (-(m*γ)+a) (b*ρ m) := by
  refine ⟨amplitudeSum m,?_⟩
  intro x _ hs hz
  apply exclude_packed hm hr hv hg hz ha
  have he := hs.bound (mul_nonneg hb.le (rho_pos hm).le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    (show b*ρ m ≤ ρ m/8 by nlinarith [rho_pos hm]) (norm_nonneg x)))
  refine le_trans ?_ he
  rw [shifted_eq,Complex.ofReal_add,add_smul,sub_add_eq_sub_sub]

/-- At the tabulated packed rate there is an actual eigenvector near
each sum and difference of the two corrected trial states. -/
theorem full_directions (hm : 0 < m) (hv : v.1 ≠ i) (hb : 0 < b)
    (hc : b ≤ 1/8) (ht : 64*ρ m ≤ b^2) :
    Directions (generator (packed i v) (1+3/m)) (-(m:ℝ)-3) (ρ m)
      (b*ρ m) b (flat m) (fullMode i) := by
  have hr : ρ m ≤ 1/16 := by nlinarith
  have hρ := rho_pos hm
  have hg : 1 ≤ (1:ℝ)+3/m := by linarith [show (0:ℝ) ≤ 3/m by positivity]
  have hl := packed_detected hm hr hv hg
    (show |-ρ m| ≤ ρ m by rw [abs_neg,abs_of_pos hρ]) hb hc
  have hu := packed_detected hm hr hv hg (abs_of_pos hρ).le hb hc
  rw [← sub_eq_add_neg] at hl
  have hh : ‖op (oracle (packed i v)) (club i)‖ = 1 := by
    rw [packed_club,club_norm hm]
  have hs := pair_size (contract _) hh (flat_error hm) (full_target hm i).le
    (full_input hm hv) (by nlinarith)
  have hi := full_first_bound hm hv (1+3/m)
  have ho := full_return_bound hm i v (1+3/m)
  rw [shifted_eq] at hi ho
  have ha : 4*fullResidual m (1+3/m) ≤ b*ρ m*b := by
    nlinarith [packed_residual hm,mul_le_mul_of_nonneg_right ht hρ.le]
  have hd := detect_pair hl hu (fun _ _ => Submodule.mem_top) Submodule.mem_top
    hs (mul_pos hb hρ) (by nlinarith) hi ho ha (by linarith)
  have he : -((m:ℝ)*(1+3/m)) = -(m:ℝ)-3 := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    ring
  rwa [he] at hd

end Qatlib.Papers.WongMultimark16.Search.Physical
