/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.BoundaryPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Odd higher powers admit distinct physical target groups
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


/-- Restore the skew factor −i/2. A boundary imbalance of
−2i becomes a real norm flux of −1/2. -/
theorem flux_value {u v : Hilbert 1} (h : inner ℂ u v - inner ℂ v u = -2*Complex.I) :
    RCLike.re (inner ℂ u ((-Complex.I/2) • v)) = -1/2 := by
  rw [← inner_conj_symm v u] at h
  have hi := congrArg Complex.im h
  rw [Complex.sub_im,Complex.conj_im] at hi
  norm_num [Complex.mul_im] at hi
  have he : (inner ℂ u v).im = -1 := by linarith
  rw [inner_smul_right]
  change ((-Complex.I/2)*inner ℂ u v).re = -1/2
  rw [div_mul_eq_mul_div]
  norm_num [Complex.mul_re,he]

/-- The outgoing state is in the weak skew graph. Together
with its nonzero flux this identifies a genuine ambiguity
for every odd degree greater than two. -/
theorem odd_flux (hq : 2 < q) (ho : Odd q) : Cayley.Flux (generators q).sum := by
  let a := (q:ℝ)/4
  have ha : 1/2 < a := by
    have h : (2:ℝ) < q := by exact_mod_cast hq
    unfold a
    linarith
  have h : 4*a = (q:ℝ) := by unfold a; ring
  let u := state (outgoing_mem ha)
  let v := state (image_mem ha h)
  refine ⟨u,(-Complex.I/2) • v,?_,?_⟩
  · intro f
    rw [sum_generators,LinearMap.smul_apply,map_smul,inner_smul_right,inner_smul_left]
    change (-Complex.I/2)*inner ℂ u (inclusion 1 (energy q f)) = _
    have he : inner ℂ u (inclusion 1 (energy q f)) = inner ℂ v (inclusion 1 f) :=
      weak_energy ha h ho f
    rw [he,map_div₀,map_neg,Complex.conj_I,map_ofNat]
    ring
  have hv : RCLike.re (inner ℂ u ((-Complex.I/2) • v)) = -1/2 :=
    flux_value (physical_imbalance ha h)
  rw [hv]
  norm_num

/-- At every odd degree above two the same physical
polynomial direction on Schwartz space has at least two
different unitary realizations. -/
theorem odd_targets (hq : 2 < q) (ho : Odd q) :
    ∃ U V, Solves (generators q).sum U ∧ Solves (generators q).sum V ∧ U ≠ V :=
  Cayley.distinct (odd_flux hq ho)

/-- At every degree above two the stated derivative determines
a unique physical group exactly for the even monomials. -/
theorem uniqueness_iff (hq : 2 < q) :
    (∃! U, Solves (generators q).sum U) ↔ Even q := by
  constructor
  · intro h
    by_contra he
    obtain ⟨U,V,hu,hv,hne⟩ := odd_targets hq (Nat.not_even_iff_odd.mp he)
    exact hne (h.unique hu hv)
  rintro ⟨d,he⟩
  rw [he,← two_mul]
  exact unique_target d

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
