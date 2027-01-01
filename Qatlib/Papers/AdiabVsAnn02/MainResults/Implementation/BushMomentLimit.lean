/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform convergence and Lipschitz variation of the limiting moments

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- The moment is obtained intrinsically from the finite-spin approximation.
Its value is used only for detunings in the calibrated band. -/
def limitMoment (a : ℝ) (q : Bool) (k : ℕ) := (moment_exists a q k).choose

/-- Bounded moments at every point of the limiting band. -/
theorem limitMoment_bound (ha : Band a) (q : Bool) (k : ℕ) :
    |limitMoment a q k| ≤ normCap k :=
  ((moment_exists a q k).choose_spec ha).1

/-- Uniform rate for raw moments of all fixed orders on every regular tail. -/
theorem Ready.moment_rate (hn : Ready n) (ha : Band a) (P : Doublet n a) (q : Bool) (k : ℕ) :
    |moment n k (P.vec q)-limitMoment a q k| ≤ momentCap k/N n :=
  ((moment_exists a q k).choose_spec ha).2 n hn P

/-- Arbitrary diverging spin sizes and choices of the ordered orthonormal
basis yield the same raw moments. -/
theorem moment_limit (hI : Tendsto I atTop atTop) (P : ∀ n, Doublet (I n) a)
    (ha : Band a) (q : Bool) (k : ℕ) :
    Tendsto (fun n => moment (I n) k ((P n).vec q)) atTop (𝓝 (limitMoment a q k)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ((reciprocal (momentCap k)).comp hI)
  filter_upwards [hI.eventually ready] with n hn
  rw [Real.dist_eq]
  exact hn.moment_rate ha _ _ _

/-- Lipschitz continuity of all limiting position moments follows from the
uniform finite eigenline estimates, without differentiating infinite series. -/
theorem moment_lipschitz (ha : Band a) (hb : Band b) (q : Bool) (k : ℕ) :
    |limitMoment a q k-limitMoment b q k| ≤ 14*normCap k* |b-a| := by
  let F := fun (n : ℕ) c => states (n+1) (by omega) c
  have hu := tendsto_add_atTop_nat 1
  have ht := moment_limit hu (fun n => F n a) ha q k
  have hf := moment_limit hu (fun n => F n b) hb q k
  refine le_of_tendsto (ht.sub hf).abs ?_
  filter_upwards [hu.eventually regular_all] with n hn
  exact (hn a ha (F n a)).compare (hn b hb (F n b)) q k

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
