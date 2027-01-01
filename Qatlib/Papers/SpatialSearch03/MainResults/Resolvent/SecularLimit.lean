/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecularTerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Convergence of the subcritical secular functions at moving energies

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

/-- The response of a family of nonnegative reciprocal modes, including the
contribution of the zero Fourier mode. -/
def modeResponse (u : Frequency d → ℝ) (x : ℝ) :=
  ((∑' m : Frequency d, shiftTerm x (u m)) - 1/x) / (4*π^2)

/-- The function G from (105), in any dimension where its series converges. -/
def limitResponse (d : ℕ) : ℝ → ℝ := modeResponse (fun m : Frequency d => (frequencySq m)⁻¹)

/-- The exact finite-volume counterpart of G. -/
def finiteResponse (n d : ℕ) : ℝ → ℝ := modeResponse (modeKernel n (d:=d))

theorem limitResponse_formula (d : ℕ) (x : ℝ) :
    limitResponse d x =
      ((∑' m : Frequency d, x / (frequencySq m * (frequencySq m-x))) - 1/x) / (4*π^2) := by
  simp only [limitResponse,modeResponse,shiftTerm_formula]

/-- A convergence criterion shared by the finite-size limit and continuity
of the infinite-volume sum. The estimates hold on either side of any fixed
negative rescaled energy. -/
theorem modeResponse_limit {α : Type*} {l : Filter α} (hd : d ≤ 3)
    {x : ℝ} (hx : x < 0) {y : α → ℝ} (hy : Tendsto y l (𝓝 x))
    {u : α → Frequency d → ℝ} {C : ℝ}
    (hu : ∀ m, Tendsto (fun a => u a m) l (𝓝 (frequencySq m)⁻¹))
    (hb : ∀ᶠ a in l, ∀ m, 0 ≤ u a m ∧ (u a m)^2 ≤ C * inverseFourth m) :
    Tendsto (fun a => modeResponse (u a) (y a)) l (𝓝 (limitResponse d x)) := by
  have ht : Tendsto (fun a => ∑' m, shiftTerm (y a) (u a m)) l
      (𝓝 (∑' m : Frequency d, shiftTerm x (frequencySq m)⁻¹)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((inverseFourth_summable hd).mul_left ((1-x)*C)) ?_ ?_
    · intro m
      exact (shiftTerm_continuous hx.le (inv_nonneg.mpr
        (frequencySq_nonneg m))).tendsto.comp (hy.prodMk_nhds (hu m))
    · have hlow : x - 1 < x := by linarith
      filter_upwards [hb,hy.eventually (Iio_mem_nhds hx),hy.eventually
        (Ioi_mem_nhds hlow)] with a ha hya hxa m
      have hlo : x - 1 < y a := hxa
      have hhi : y a < 0 := hya
      refine (shiftTerm_norm hhi.le (ha m).1).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (by linarith : -(y a) ≤ 1-x) (ha m).2 (sq_nonneg _)
        (by linarith)
  exact (ht.sub (tendsto_const_nhds.div hy hx.ne)).div_const _

theorem limitResponse_continuous (hd : d ≤ 3) {x : ℝ} (hx : x < 0) :
    ContinuousAt (limitResponse d) x := by
  refine modeResponse_limit (u:=fun _ m => (frequencySq m)⁻¹) (C:=1)
    hd hx tendsto_id (fun _ => tendsto_const_nhds) ?_
  exact Eventually.of_forall fun _ m => ⟨inv_nonneg.mpr (frequencySq_nonneg m),
    by rw [one_mul,inverseFourth]⟩

/-- The energies may vary with n. Explicitly tracking that dependence
distinguishes the energy scalings in dimensions two and three. -/
theorem finiteResponse_limit (hd : d ≤ 3) {x : ℝ} (hx : x < 0) {y : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => finiteResponse n d (y n)) atTop (𝓝 (limitResponse d x)) := by
  refine modeResponse_limit (u:=modeKernel) (C:=(4 * π^2)^2) hd hx hy modeKernel_limit ?_
  filter_upwards [eventually_gt_atTop 0] with n hn m
  exact ⟨(modeKernel_bounds hn m).1,modeKernel_square hn m⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
