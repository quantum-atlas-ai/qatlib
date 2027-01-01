/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform reciprocal-length convergence of the translated finite levels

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

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- The limit of every aligned column is the exact unshifted scalar level.
The constants do not depend on the detuning or on the choice of eigenvectors. -/
theorem Ready.rate (hn : Ready n) (ha : Band a) (P : Doublet n a) (q : Bool) :
    |P.val q-Hermite.energy q a| ≤ 2*defectCap/N n := by
  let D := fun m : ℕ => states (m+1) (by omega) a
  have hu := tendsto_add_atTop_nat 1
  have ht := spin_limit hu D ha q
  rw [abs_sub_comm]
  refine le_of_tendsto ((ht.sub_const (P.val q)).abs) ?_
  filter_upwards [hu.eventually ready,hu.eventually (eventually_ge_atTop n)] with m hm h
  rw [mul_div_assoc]
  exact hn.levels hm h ha _ (D m) q

/-- Error bound for the whole ordered splitting. -/
theorem Ready.gap_rate (hn : Ready n) (ha : Band a) (P : Doublet n a) :
    |delta P-Hermite.separation a| ≤ 4*defectCap/N n := by
  have ht := abs_le.mp (hn.rate ha P true)
  have hf := abs_le.mp (hn.rate ha P false)
  rw [delta,Hermite.separation]
  rw [mul_div_assoc] at ht hf ⊢
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,hf.1,hf.2]

/-- Uniform sign-independent bounds on the two finite energies. -/
theorem Regular.absolute (h : Regular P) (q : Bool) : |P.val q| ≤ 1 := by
  have hh := change_bound h.size h.band (P.vec q)
  rw [P.unit,(P.state q).energy] at hh
  exact abs_le.mpr ⟨by linarith only [hh,mass_nn n (change n (P.vec q))],
    by linarith only [h.ceiling q]⟩

/-- Scalar energy levels inherit the finite Lipschitz bound. -/
theorem band_lipschitz (ha : Band a) (hb : Band b) (q : Bool) :
    |Hermite.energy q b-Hermite.energy q a| ≤ |b-a| := by
  let F := fun (n : ℕ) (c : ℝ) => states (n+1) (by omega) c
  have hu := tendsto_add_atTop_nat 1
  have ht := spin_limit hu (fun n => F n b) hb q
  have hf := spin_limit hu (fun n => F n a) ha q
  refine le_of_tendsto (ht.sub hf).abs ?_
  filter_upwards [hu.eventually regular_all] with n hn
  exact (hn a ha (F n a)).close (hn b hb (F n b)) q

/-- Absolute control of the limiting energies on this same interval. -/
theorem band_abs (ha : Band a) (q : Bool) : |Hermite.energy q a| ≤ 1 := by
  let F := fun (n : ℕ) => states (n+1) (by omega) a
  have hu := tendsto_add_atTop_nat 1
  refine le_of_tendsto (spin_limit hu F ha q).abs ?_
  filter_upwards [hu.eventually regular_all] with n hn
  exact (hn a ha (F n)).absolute q

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
