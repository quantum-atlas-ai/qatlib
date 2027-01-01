/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeResonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordered second level at the resonant parameter

Combining the exact nodal excitation with the binomial lower bound
identifies the second level. A positive lower test for the remaining
ground energy then suffices for an upper bound on the actual gap.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Matrix Real Set Tunneling
variable {m : ℕ} {d : ℝ}

/-- The true second energy at resonance is exactly the first linear
excitation. A zero next to a nonzero component proves the nodal
eigenmode cannot belong to the ground eigenspace. -/
theorem second_eq (hm : 0 < m) (hd : 0 < d)
    {u : Fin (4*m+1) → ℝ} (hu : Ground (spikeField (4*m) d (resonance d)) u) :
    let s := resonance d
    mean u (spikeField (4*m) d s)+spikeFieldGap (4*m) d s =
      offset (4*m) d s+scale d s := by
  intro s
  have hs : s ∈ Ico (0:ℝ) 1 := ⟨(resonance_mem hd).1.le,(resonance_mem hd).2⟩
  let i : Fin (4*m) := ⟨m,by omega⟩
  let v := dress (4*m) (bias d s) (mode m)
  have he : spikeField (4*m) d s *ᵥ v = (offset (4*m) d s+scale d s) • v :=
    excitation hd m
  have hz : v i.castSucc = 0 := by simp [v,i,dress,mode]
  have hn : v i.succ ≠ 0 := by
    have hp := root_pos (interior hd hs) (show m+1 ≤ 4*m by omega)
    simpa [v,i,dress,mode] using hp.ne'
  refine le_antisymm ?_ (spike_second (by omega) hd hs hu)
  exact nodal_test (spikeField_isHermitian _ _ _) (off _ hd hs.2.le)
    (by rw [Fintype.card_fin]; omega) he hz hn (negative hd hs.2 i) hu

/-- It now suffices to give a strictly positive comparison function
with a pointwise lower test for the conjugated operator. -/
theorem upper_test (hm : 0 < m) (hd : 0 < d) {f : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ w ≤ 4*m, 0 < f w)
    (he : ∀ w ≤ 4*m, (offset (4*m) d (resonance d)+scale d (resonance d)-ε)*f w ≤
      operator (4*m) d (resonance d) f w) :
    spikeFieldGap (4*m) d (resonance d) ≤ ε := by
  let s := resonance d
  let A := spikeField (4*m) d s
  let v := dress (4*m) (bias d s) f
  have ha := spikeField_isHermitian (4*m) d s
  have hs : s ∈ Ico (0:ℝ) 1 := ⟨(resonance_mem hd).1.le,(resonance_mem hd).2⟩
  obtain ⟨u,hu,_⟩ := separated ha (by rw [Fintype.card_fin]; omega)
  have hv (i) : 0 < v i :=
    mul_pos (root_pos (interior hd hs) (by omega)) (hp _ (by omega))
  have h (i : Fin (4*m+1)) :
      (offset (4*m) d s+scale d s-ε)*v i ≤ (A *ᵥ v) i := by
    unfold A v
    rw [transform hd hs,dress,dress,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he _ (by omega))
      (root_pos (interior hd hs) (by omega)).le
  have hh := positive_test ha (off _ hd hs.2.le) hu hv h
  have hx := second_eq hm hd hu
  unfold s at *
  linarith only [hh,hx]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
