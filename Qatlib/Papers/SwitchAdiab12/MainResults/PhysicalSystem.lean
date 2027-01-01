/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Heisenberg
public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralBranch

@[expose] public section

/-!
# Realizing the original switching model

The projection in [ElgartHagedorn2012SwitchAdiab, Theorem I.2] acts on
the full isolated eigenspace. Each normalized initial vector in that space
can be evolved by the ordered solution of (I.1), with the same operator
error bound.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Evolution

/-- The original library interface instantiated with genuine spectral projections
and the ordered evolution of the supplied vector v for each duration τ. -/
def system (v : E) : SwitchModel.SwitchAdiabaticData E where
  H := A.H
  P := A.P
  Eeig := A.energy
  g := A.gap
  psiI := v
  psi := fun τ => state A.H τ v

/-- The canonical branch satisfies both projection conditions and the residual gap
bound in the existing switching interface for every choice of input vector. -/
theorem spectral_promises (v : E) :
    (A.system v).IsOrthogonalProjection ∧ (A.system v).HasGap := by
  refine ⟨⟨fun s => (A.isolated s).idempotent, fun s => (A.isolated s).proj_norm.le⟩,
    A.gap_pos, fun s _ => ⟨?_, ?_⟩⟩
  · change A.H s * A.P s = (A.energy s : ℂ) • A.P s
    rw [Complex.coe_smul]
    exact (A.isolated s).mul_proj
  · intro x
    change A.gap * ‖x - A.P s x‖ ≤
      ‖(A.H s - (A.energy s : ℂ) • (1 : (E →L[ℂ] E))) (x - A.P s x)‖
    rw [Complex.coe_smul]
    have hz : shifted (A.H s) (A.energy s) (A.P s x) = 0 :=
      DFunLike.congr_fun (A.isolated s).shift_proj x
    change _ ≤ ‖shifted (A.H s) (A.energy s) (x - A.P s x)‖
    rw [map_sub, hz, sub_zero]
    exact (A.isolated s).gap_action x

/-- Every vector generates an actual solution of the rescaled Schrödinger
equation simultaneously for all durations in the original interface. -/
theorem solves_state (v : E) : (A.system v).SolvesSchrodinger :=
  fun τ => ⟨state_derivative A.smooth.continuous τ v, state_initial A.smooth.continuous τ v⟩

/-- An initial unit eigenvector at the selected energy fulfills the library's
initial-state predicate, which records normalization and projection membership. -/
theorem initial_eigenvector {v : E} (hv : ‖v‖ = 1) (he : A.H 0 v = A.energy 0 • v) :
    (A.system v).InitialGround := ⟨((A.isolated 0).fixes_iff v).mpr he, hv⟩

/-- The distance of any evolved unit vector initially in the branch from the
current eigenspace is at most the norm error for the transported full projection. -/
theorem state_error_le {v : E} (hv : ‖v‖ = 1) (he : A.H 0 v = A.energy 0 • v) (τ s : ℝ) :
    Metric.infDist (state A.H τ v s) (Set.range (A.P s)) ≤
      ‖transport A.H τ (A.P 0) s - A.P s‖ := by
  let x := state A.H τ v s
  have hh (t : ℝ) : IsSelfAdjoint (A.H t) := (A.isolated t).hermitian
  have hi : A.P 0 v = v := ((A.isolated 0).fixes_iff v).mpr he
  have hx : transport A.H τ (A.P 0) s x = x :=
    transport_state A.smooth.continuous hh hi τ s
  have hn : ‖x‖ = 1 := (state_norm A.smooth.continuous hh τ v s).trans hv
  refine le_trans (Metric.infDist_le_dist_of_mem (show A.P s x ∈ Set.range (A.P s) from
    ⟨x, rfl⟩)) ?_
  have ht := (transport A.H τ (A.P 0) s - A.P s).le_opNorm x
  rw [sub_apply, hx, hn, mul_one] at ht
  rw [dist_eq_norm]
  exact ht

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
