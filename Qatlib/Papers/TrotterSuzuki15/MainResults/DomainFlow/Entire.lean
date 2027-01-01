/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Rows
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unbounded finite Lie representations have convergent adjoint expansions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

variable {J : Type} [Fintype J]
  {hs : List (Flow D)} {X : Flow D} {H : J → Operator D}
  {γ : J → J → J → ℝ} {B y t : ℝ}


/-- Exponential factorial weights are summable for every real input. -/
theorem summable_weights (a : ℝ) : Summable (weight a) := by
  simpa only [smul_eq_mul,inv_mul_eq_div,weight] using!
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).summable

/-- Exponential growth in the number of brackets still leaves an
arbitrarily small factorial remainder at every fixed duration. -/
theorem weights_decay (x B y : ℝ) :
    Tendsto (fun j => weight x j * (B^j*y)) atTop (𝓝 0) := by
  refine ((summable_weights (x*B)).mul_right y).tendsto_atTop_zero.congr'
    (Eventually.of_forall fun j => ?_)
  unfold weight
  rw [mul_pow]
  ring

variable [Nonempty J]

/-- All displaced Taylor remainder conditions follow from just the
finite structure relations and the common-domain regularity. No
separate bound on the size of any displaced height is assumed. -/
theorem Represents.controlled (h : Represents hs X H γ) (N : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    Controlled hs N d := by
  intro g hg v
  let z := fun s => g.act (-s) v
  let y := height H z d
  let B := rowMax γ
  have hB : 0 ≤ B := rowMax_nn γ
  have hc (i : J) : Continuous (fun s => H i (z s)) := h.displaced hg v i
  have hy : 0 ≤ y := height_nn hc hd
  refine ⟨fun j => B^j*y,fun j => by positivity,?_,weights_decay _ _ _⟩
  exact fun _ hs' => h.measured (rowMax_bound γ) hB hy _ (height_bound hc hs')

/-- The true exact-orbit maximum is bounded by the corresponding
computed structure and height maxima, at every degree. -/
theorem Represents.profile (h : Represents hs X H γ) (hl : 0 < hs.length)
    (v : D) (ht : 0 ≤ t) (j : ℕ) :
    maximum hs X v t j ≤ (rowMax γ)^j * height H (fun a => X.act a v) t := by
  have hc (i : J) := h.continuous i v
  exact h.maximum_bound hl v ht (rowMax_bound γ) (rowMax_nn γ)
    (fun _ hs' => height_bound hc hs') (height_nn hc ht) j

/-- The printed source series is genuinely absolutely summable at
every finite time for each finite-dimensional regular representation,
including those whose Hilbert space is infinite dimensional. -/
theorem Represents.converges (h : Represents hs X H γ) (hl : 0 < hs.length)
    (v : D) (ht : 0 ≤ t) {q : ℕ} (hq : 0 < q) (N r : ℕ) :
    Converges q N r t (maximum hs X v t) := by
  let y := height H (fun a => X.act a v) t
  have hy : 0 ≤ y := height_nn (fun i => h.continuous i v) ht
  have hB := rowMax_nn γ
  let x := 6*N*N*(t/r)*rowMax γ
  have hw : Summable fun i : ℕ => weight x (q+i) * y :=
    ((summable_weights x).mul_right y).comp_injective (i := fun i : ℕ => q+i)
      (by intro a b h; exact Nat.add_left_cancel h)
  rw [converges_iff hq]
  exact Summable.of_nonneg_of_le
    (fun i => rate_nn N (by positivity) (h.exact.nonnegative hl v ht) (q+i))
    (fun i => rate_le_weight N (by omega) (by positivity) hB hy (h.profile hl v ht (q+i))) hw

/-- For a finite Lie family on a regular domain the exact series
budget alone is sufficient at any positive segment count. -/
theorem Represents.criterion (h : Represents hs X H γ) (hl : 0 < hs.length)
    (v : D) (k : ℕ) {r : ℕ} {ε : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hb : budget (2*(k+1)) (2*hs.length*5^k) r t (maximum hs X v t) ≤ ε) :
    Simulates hs X v k r t ε :=
  h.exact.criterion hl v k ht hr (h.controlled _ (by positivity))
    (h.converges hl v ht (by positivity) _ _) hb

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
