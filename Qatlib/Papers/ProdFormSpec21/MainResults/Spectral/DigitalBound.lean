/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SampleGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A direct finite bound for the actual two digital products
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- The true unsplit product of (23) transports the
ordered initial spectral line to the matching target
line with the claimed inverse-time error scale. -/
theorem ideal_bound (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (ht : 0 < t) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖)
    (hs : ShortPulse F G (t/M)) (hd : DriveGap hf hg M i gap) :
    adiabaticError (idealSweep F G t M) (level hf i) (level hg i) ≤
      124800*‖F-G‖^2/(t*gap^3) := by
  have hδ : 0 < t/M := by positivity
  have hb := hs.bounds hδ
  have hv := exact_variation hf hg M hδ hb.2.1
  have h := ordered_sweep hm ht hl hx hb.2.2.2
    (fun n => drive_hermitian hf hg (sampleAt M n))
    (fun n hn => (hs.drive hδ hm hn).trans (by norm_num)) hd (fun _ _ => rfl) hv
  obtain ⟨ha,hb'⟩ := drive_levels hf hg hm i
  rw [ha,hb'] at h
  exact h

/-- The actual Trotterized product of (25) is estimated
directly, with the gap of its principal sample generators.
No continuous-limit approximation is used. -/
theorem split_bound (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (ht : 0 < t) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖)
    (hs : ShortPulse F G (t/M))
    (hd : SplitGap hf hg (by positivity : 0 < t/M) M i gap) :
    trotterErr (splitSweep F G t M) (level hf i) (level hg i) ≤
      124800*‖F-G‖^2/(t*gap^3) := by
  have hδ : 0 < t/M := by positivity
  have hb := hs.bounds hδ
  have hv := split_variation hf hg M hδ hb.2.2.1
  have h := ordered_sweep hm ht hl hx hb.2.2.2
    (sample_hermitian hf hg hδ M)
    (fun n hn => generator_sample_bound hf hg hδ hs hm hn) hd
    (fun n _ => (sample_effective hf hg hδ M n).2.1) hv
  obtain ⟨ha,hb'⟩ := split_levels hf hg hδ hs hm i
  rw [ha,hb'] at h
  exact h

/-- A direct finite bound for (29), already of the scale
of the first term in (35). Both gaps are required only
at the actual sampling points of the two paths. -/
theorem digital_bound (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (ht : 0 < t) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖)
    (hs : ShortPulse F G (t/M)) (hd : DriveGap hf hg M i gap)
    (hd' : SplitGap hf hg (by positivity : 0 < t/M) M i gap) :
    totalTrotterError (idealSweep F G t M) (splitSweep F G t M) (level hf i) ≤
      249600*‖F-G‖^2/(t*gap^3) := by
  refine (proposition1_triangle _ _ _ (level hg i)).trans ?_
  exact (add_le_add (ideal_bound hf hg hm ht hl hx hs hd)
    (split_bound hf hg hm ht hl hx hs hd')).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
