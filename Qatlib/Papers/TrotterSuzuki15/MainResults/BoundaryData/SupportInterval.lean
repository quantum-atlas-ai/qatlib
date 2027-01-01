/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.OuterHamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite support cannot persist under anharmonic evolution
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


namespace Support
open EvenCore.Population
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- The zero-tolerance low-support predicate implies the
corresponding orthogonality condition on the entire space. -/
theorem below_of_exact (h : NearLow n 0 z) : Below (n+1) z := by
  obtain ⟨f,hl,_,hd⟩ := h
  have hz := dist_le_zero.mp hd
  rw [hz]
  intro g hg
  obtain ⟨r,e,a,ν,he,hν,hh,rfl⟩ := hl
  rw [map_sum,inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hn : Number (ν j 0) (e j) := ⟨he.1 j,by rw [harmonic_eq];exact hh j 0⟩
  have hg' : inner ℂ (inclusion 1 g) (inclusion 1 (mode (ν j 0))) = 0 := by
    change inner ℂ g (mode (ν j 0)) = 0
    rw [← inner_conj_symm g (mode (ν j 0)),hg _ (Nat.lt_succ_of_le (hν _ _)),map_zero]
  rw [map_smul,inner_smul_right,hn.level.single,inner_smul_right,hg',mul_zero,mul_zero]

/-- A test whose pairing with the trajectory vanishes on an
open interval also vanishes there after applying the generator.
Differentiation acts on the smooth test alone. -/
theorem vanish_derivative (h : Solves (generators q).sum U)
    (hz : ∀ s ∈ Ioo 0 t, inner ℂ (inclusion 1 f) (U s z) = 0)
    {s : ℝ} (hs : s ∈ Ioo 0 t) :
    inner ℂ (inclusion 1 ((generators q).sum f)) (U s z) = 0 := by
  have he : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 0] fun a => inner ℂ (U a (inclusion 1 f)) (U s z) := by
    have ht : Tendsto (fun a : ℝ => s-a) (𝓝 0) (𝓝 s) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub (show Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) from tendsto_id)
    filter_upwards [ht (isOpen_Ioo.mem_nhds hs)] with a ha
    have hu : U s z = U a (U (s-a) z) := by rw [← h.2.1,add_sub_cancel]
    rw [hu,LinearIsometryEquiv.inner_map_map,hz _ ha]
  have hd := (h.2.2 f).inner ℂ (hasDerivAt_const (0:ℝ) (U s z))
  have hh := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const 0 _)
  simpa only [inner_zero_right,zero_add] using hh

/-- If the entire open trajectory is supported below n+1,
then the top candidate coefficient n must also vanish. -/
theorem below_step (hq : 2 < q) (h : Solves (generators q).sum U)
    (hz : ∀ s ∈ Ioo 0 t, Below (n+1) (U s z)) :
    ∀ s ∈ Ioo 0 t, Below n (U s z) := by
  intro s hs
  refine (hz s hs).step (generator_outer hq n) (vanish_derivative h ?_ hs)
  intro u hu
  exact hz u hu _ fun j hj => (first_mode _).1 j (by omega)

/-- No nonzero physical orbit of an anharmonic power can
remain in a fixed finite number cutoff for a positive duration.
The assertion is independent of a realization at infinity. -/
theorem impossible (hq : 2 < q) (h : Solves (generators q).sum U)
    (ht : 0 < t) (hz : LowOrbit U z n t 0) : z = 0 := by
  have hh (k : ℕ) : (∀ s ∈ Ioo 0 t, Below k (U s z)) → z = 0 := by
    induction k with
    | zero =>
      intro he
      have ha := (he (t/2) ⟨half_pos ht,half_lt_self ht⟩).zero
      exact (U (t/2)).injective (ha.trans (map_zero _).symm)
    | succ k ih => exact fun he => ih (below_step hq h he)
  exact hh (n+1) (fun s hs => below_of_exact (hz s (Ioo_subset_Icc_self hs)))

end Support

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
