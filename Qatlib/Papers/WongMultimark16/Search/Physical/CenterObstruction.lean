/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.AbsoluteShift
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedCritical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absolute centers cannot be silently dropped at the corrected rates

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

/-- At a corrected first rate with nonzero second coefficient, the two
directions cannot both have the unshifted absolute energies printed for
the leading rate. The splitting itself is unchanged at leading order. -/
theorem Leading.Expanded.unshifted {f : ℕ → ℝ} (hf : Leading.Expanded (firstCenter k) b f)
    (hb : b ≠ 0) (hs : tableCounts p k) (hp : 0 < p) (hk : 0 < k) (q : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ F G B : Finset (Vertex m), TableOne p k q F G B →
    ¬ Directions (generator F (f m)) (-firstCenter k) (firstCoupling m p k)
      (1/4*firstCoupling m p k) (1/4) (uniform G) (uniform B) := by
  have he := rho_limit.const_mul (firstCenter k*Real.sqrt p)
  rw [mul_zero] at he
  filter_upwards [hf.eigenstates hs hp hk q (show (0:ℝ) < 1/4 by norm_num) (by norm_num),
    he.eventually_lt_const (abs_pos.mpr hb),eventually_gt_atTop 0] with m h ht hm
  intro F G B hu hz
  have hn : ‖uniform G‖ = 1 := by
    apply uniform_norm
    rw [hu.2.2.2.1]
    have := hu.1
    exact Nat.mul_pos (by omega) (by omega)
  have hg := (h F G B hu).overlap hz (generator_hermitian _ _) hn
  have hf' : firstCoupling m p k < |b| / m := by
    rw [firstCoupling,pow_succ,rho_sq]
    convert div_lt_div_of_pos_right ht (by positivity : 0 < (m:ℝ)) using 1
    ring
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,
    show |(m:ℝ)| = m by exact abs_of_nonneg (Nat.cast_nonneg m)] at hg
  linarith [abs_nonneg b,show 0 ≤ |b| / (m:ℝ) by positivity]

namespace PackedDiagram

/-- In the unshifted Hamiltonian the B.2 pair cannot be centered at
−3. Its full-graph center is −M−3. -/
theorem absolute :
    ∀ᶠ m : ℕ in atTop, ∀ e : Fin 2 ↪ Label m,
    ¬ Directions (generator (packed (e 0) (lastMark e)) (1+3/m)) (-3) (ρ m)
      ((1/4)*ρ m) (1/4) ((data m).embed (paint (special e) table) (ket 6))
      ((data m).embed (paint (special e) table) (ket 1)) := by
  filter_upwards [limiting (show (0:ℝ) < 1/4 by norm_num) le_rfl,
    eventually_ge_atTop 3] with m h hm
  intro e he
  have hp : 0 < m := by omega
  have hn := (realize e hm).isometry (ket 6)
  rw [ket_norm] at hn
  have hx := (h e).overlap he (generator_hermitian _ _) hn
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_of_nonneg (Nat.cast_nonneg m)] at hx
  linarith [rho_le hp,show (3:ℝ) ≤ m by exact_mod_cast hm]

end PackedDiagram

end Qatlib.Papers.WongMultimark16.Search.Physical
