/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Counterexample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A true odd-potential trajectory violates the step from small tails to a global bound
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


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


/-- Even with a valid fixed-order bound, the uniform positive
trajectory tolerance cannot replace the measured segment sum.
On the very same instance the actual word has the (17) charge
but fails by a fixed amount, and the segment sum exceeds ε/4. -/
theorem Recurrent.mesh_gap (h : Recurrent q k U m t η) (hu : Solves (generators q).sum U)
    (hq : 2 ≤ q) (ht : 0 < t) (hη : 0 < η) (hC : 0 < C) (hv : Valid q k C)
    {ρ : ℝ → ℝ} (hρ : MonotoneOn ρ (Ioi 0)) (hp : ∀ x : ℝ, 0 < x → 0 < ρ x)
    (hE : 0 < E) (N : ℕ) :
    ∃ (n : ℕ) (ε : ℝ), N ≤ n ∧ 1 ≤ n ∧ 0 < ε ∧ ε ≤ E ∧ ε < η ∧
      let z := inclusion 1 (mode m)
      let r := subdivisions q k C (width n) t ε
      let w := Anharmonic.scheme q k n C t ε
      LowOrbit U z n t (ρ ε) ∧
      ε/4 < discarded U z n r t ∧ w.length = r*(4*5^k) ∧
      (∀ G ∈ w, Allowed (generators q) G) ∧
      (w.length:ℝ) ≤ coefficient k C*eq17Bound (k+1) q n t ε + 4*5^k ∧
      η < ‖U t z - product w z‖ := by
  obtain ⟨n,ε,hn,h₁,he,hb,hl,hz,hh⟩ := h.scheme hu hq ht hη hC hρ hp hE N
  refine ⟨n,ε,hn,h₁,he,hb,hl,hz,?_,word_length _ _ _ _,word_allowed _ _ _ _,
    (rounded_count k hq hC h₁ ht.le he).2,hh⟩
  by_contra! hx
  have h₀ := (number_mode m).norm.le
  exact (hl.trans hh).not_ge (hv.at_cutoff hC h₁ ht.le he hu h₀ ((budget_iff h₀).mpr hx))

/-- For every odd degree above two, including three and five,
there are true number trajectories with uniform norm tails bounded by
arbitrarily small ε/4 for which the prescribed
list fails and the segment assumption demonstrably fails. -/
theorem odd_mesh_gap (hq : 2 < q) (ho : Odd q) (k : ℕ) :
    ∃ U, Solves (generators q).sum U ∧
      ∃ (m : ℕ) (t η C : ℝ), 0 < t ∧ 0 < η ∧ 0 < C ∧ Valid q k C ∧
        ∀ E : ℝ, 0 < E → ∀ N : ℕ,
        ∃ (n : ℕ) (ε : ℝ), N ≤ n ∧ 1 ≤ n ∧ 0 < ε ∧ ε ≤ E ∧ ε < η ∧
          let z := inclusion 1 (mode m)
          let r := subdivisions q k C (width n) t ε
          let w := scheme q k n C t ε
          (∀ s ∈ Icc 0 t, tail mode (n+1) (U s z) ≤ (ε/4)^2) ∧
          ε/4 < discarded U z n r t ∧ w.length = r*(4*5^k) ∧
          (∀ G ∈ w, Allowed (generators q) G) ∧
          (w.length:ℝ) ≤ coefficient k C*eq17Bound (k+1) q n t ε + 4*5^k ∧
          η < ‖U t z - product w z‖ := by
  obtain ⟨U,hu,m,t,η,ht,hη,hf⟩ := recurring hq ho k
  obtain ⟨C,hC,hv⟩ := global_bound hq.le k
  refine ⟨U,hu,m,t,η,C,ht,hη,hC,hv,fun E hE N => ?_⟩
  obtain ⟨n,ε,hn,h₁,he,hb,hl,hz,hh⟩ := hf.mesh_gap hu hq.le ht hη hC hv
    (ρ := fun ε => ε/4) (fun _ _ _ _ hs => by dsimp only;linarith)
      (fun _ hx => by positivity) hE N
  exact ⟨n,ε,hn,h₁,he,hb,hl,(orbit_iff (number_mode m).norm.le (by positivity)).mp hz,hh⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
