/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.QuadraticRate
public import Qatlib.Papers.WongMultimark16.Search.Physical.TableDirections
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The common energy shifts and both eigenstate directions in Table 1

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

/-- Perturb just the center, allowing the energy interval to expand. -/
theorem Mode.center {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ} {z : EuclideanSpace ℂ V}
    (h : Mode H a ε t z) (hc : |a-b| ≤ δ) : Mode H b (ε+δ) t z := by
  obtain ⟨e,u,he,hu,hh,hz⟩ := h
  exact ⟨e,u,(abs_sub_le e a b).trans_lt (add_lt_add_of_lt_of_le he hc),hu,hh,hz⟩

/-- Both directions move together. -/
theorem Directions.center {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
    {z w : EuclideanSpace ℂ V} (h : Directions H a γ ε t z w) (hc : |a-b| ≤ δ) :
    Directions H b γ (ε+δ) t z w :=
  ⟨h.1.center (by rwa [sub_sub_sub_cancel_right]),
    h.2.center (by rwa [add_sub_add_right_eq_sub])⟩

/-- Changing from −Mγ to the first two terms of its asymptotic expansion
costs an arbitrarily small fraction of the physical splitting. -/
theorem Leading.Expanded.center {f : ℕ → ℝ} (hf : Leading.Expanded (firstCenter k) b f)
    (hp : 0 < p) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, |-((m:ℝ)*f m)-(-firstCenter k-b/m)| ≤ a*firstCoupling m p k := by
  have hz : 0 < a*(firstCenter k*Real.sqrt p) := by
    have := firstCenter_pos k
    positivity
  have he := Tendsto.abs hf
  rw [abs_zero] at he
  filter_upwards [he.eventually_lt_const hz,eventually_gt_atTop 0] with m h hm
  have hs : -((m:ℝ)*f m)-(-firstCenter k-b/m) =
      -(ρ m)^3 * (Real.sqrt m*(m*(m*f m-firstCenter k)-b)) := by
    rw [pow_succ,rho_sq,show -(1/(m:ℝ)*ρ m) * (Real.sqrt m*(m*(m*f m-firstCenter k)-b)) =
      -(1/(m:ℝ)) * (Real.sqrt m*ρ m) * (m*(m*f m-firstCenter k)-b) by ring,sqrt_rho hm]
    field_simp
    ring
  rw [hs,abs_mul,abs_neg,abs_of_pos (pow_pos (rho_pos hm) _),firstCoupling,← mul_assoc,
    mul_comm (a*_)]
  exact mul_le_mul_of_nonneg_left h.le (pow_nonneg (rho_pos hm).le _)

/-- For the corrected rates this locates actual full-graph eigenvectors
with energies −(k+1)−b/M ± (k+1)√p/M^(3/2) up to little-o of the half-gap. -/
theorem Leading.Expanded.eigenstates {f : ℕ → ℝ} (hf : Leading.Expanded (firstCenter k) b f)
    (hs : tableCounts p k) (hp : 0 < p) (hk : 0 < k) (q : ℕ) (ha : 0 < a) (hc : a ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ F G B : Finset (Vertex m), TableOne p k q F G B →
    Directions (generator F (f m)) (-firstCenter k-b/m) (firstCoupling m p k)
      (a*firstCoupling m p k) a (uniform G) (uniform B) := by
  filter_upwards [table_directions hs hp hk hf.tuned q ha hc,hf.center hp (half_pos ha)]
    with m h ht
  intro F G B hu
  have he := (h F G B hu).1.center ht
  rwa [← add_mul,add_halves] at he

end Qatlib.Papers.WongMultimark16.Search.Physical
