/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Expanded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tracking comparison for the entire complex ground eigenspace
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution WeightSector Annealing
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open BushGap (ket ket_unit)
open scoped Matrix.Norms.L2Operator

/-- Membership in the complex ground eigenspace of the full matrix.
It permits any scalar multiple, including a spectral projection. -/
def InGround (q n : ℕ) (s : ℝ) (x : Whole n) : Prop :=
  Hamiltonian q n s x = (groundEnergy (Hamiltonian q n s):ℂ) • x

/-- Compression of a ground eigenspace vector lies on the real sector
ground line. It could be zero for an orthogonal full vector. -/
theorem projected_line (hq : 3 ≤ q) (hn : 3 ≤ n) (hs : s ≤ 1)
    {v : Whole n} (hv : InGround q n s v) :
    ∃ u, Ground (symH q n s) u ∧ ∃ c : ℂ, (embed n).adjoint v = c • ket u := by
  obtain ⟨u,hu,he,hr⟩ := separated (symH_isHermitian q n s) (by rw [Fintype.card_fin]; omega)
  refine ⟨u,hu,complex_line hu hr (symmetric_positive_at hq hn hs) (ground_le_sector hu.1 he) ?_⟩
  change generator q n s ((embed n).adjoint v) = _
  rw [compress_action,hv,map_smul]

private theorem recover (x : Sector n) : (embed n).adjoint (embed n x) = x := by
  have h := (embed n).norm_map_iff_adjoint_comp_self.mp WeightSector.isometry
  exact DFunLike.congr_fun h x

private theorem contract (x : Whole n) : ‖(embed n).adjoint x‖ ≤ ‖x‖ := by
  have h : ‖(embed n).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (embed n).opNorm_le_bound zero_le_one
      (fun v => by rw [WeightSector.isometry,one_mul])
  simpa only [one_mul] using (embed n).adjoint.le_of_opNorm_le h x

/-- If a sector state is close to the ground eigenspace in the full
Hilbert space, its distance to some multiple of the real sector
ground vector is no larger. -/
theorem reduce_error (hq : 3 ≤ q) (hn : 3 ≤ n) (hs : s ≤ 1)
    {v : Whole n} (hv : InGround q n s v) (x : Sector n) :
    ∃ u, Ground (symH q n s) u ∧ ∃ c : ℂ, ‖x-c • ket u‖ ≤ ‖embed n x-v‖ := by
  obtain ⟨u,hu,c,hc⟩ := projected_line hq hn hs hv
  have h := contract (embed n x-v)
  rw [map_sub,recover,hc] at h
  exact ⟨u,hu,c,h⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
