/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Position moments of low eigenstates without a phase convention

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


/-- Raw position moment on the translated spin. -/
def moment (n k : ℕ) (f : ℕ → ℝ) := dot n (times n k f) f

/-- Uniform norm bound for the kth position power on a low eigenstate. -/
def normCap (k : ℕ) := cap (powerBound envelope k)

/-- The bound is strictly positive. -/
theorem norm_pos (k : ℕ) : 0 < normCap k := cap_pos _

/-- The same position-power bound applies to a column transplanted to a
different spin by identifying occupation amplitudes. -/
theorem Regular.cross_power (h : Regular P) (hf : Dual n f (P.vec q)) (hs : Short (n+1) f)
    (hg : Dual m f g) (k : ℕ) : mass₁ m (times m k g) ≤ normCap k^2 := by
  rw [(power_dual hg k).mass]
  exact ((h.major hf hs).power m k).capped m

/-- Every fixed power of position applied to a selected low vector has
uniformly bounded norm, over both levels and all regular spins. -/
theorem Regular.position (h : Regular P) (q : Bool) (k : ℕ) :
    mass₁ n (times n k (P.vec q)) ≤ normCap k^2 := by
  obtain ⟨f,hf,hs⟩ := short_dual n (P.vec q)
  exact h.cross_power hf hs hf k

/-- Absolute bound of each raw moment. -/
theorem Regular.moment_bound (h : Regular P) (q : Bool) (k : ℕ) :
    |moment n k (P.vec q)| ≤ normCap k := by
  simpa [moment] using dot_le (norm_pos k).le zero_le_one (h.position q k)
    (by simpa using (P.unit q).le)

/-- A sign-independent change of diagonal expectation. The two projection
errors are measured on the opposite vectors. -/
theorem moment_difference (n k : ℕ) (f g : ℕ → ℝ) :
    (moment n k f-moment n k g)*dot n f g =
      dot n (away n g f) (times n k g)-dot n (away n f g) (times n k f) := by
  have hh : dot n g (times n k g) = moment n k g := exchange _ _ _
  have ht : dot n f (times n k f) = moment n k f := exchange _ _ _
  have hc : dot n f (times n k g) = dot n g (times n k f) := by
    rw [dot,dot]
    exact sum_congr rfl fun _ _ => by simp only [times];ring
  rw [away,away,sub_dot,sub_dot,scale_dot,scale_dot,hh,ht,hc,exchange n g f]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
