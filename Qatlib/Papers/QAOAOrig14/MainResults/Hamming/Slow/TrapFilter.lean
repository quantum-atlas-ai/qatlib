/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLimit
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapSingular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The low-energy window and its exact action on eigenvectors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- Scale used to place the entire shifted spectrum in the unit ball. -/
def stretch (n : ℕ) := (8*(n:ℝ)^3)⁻¹

/-- The spectral window vanishes for energies at least n³/5. -/
def scalarWindow (n : ℕ) (x : ℝ) := (max (1/40 - stretch n*x) 0)^2

/-- Actual low-energy filter on the auxiliary matrix, with no
hypothesis on multiplicities or a gap inside the selected window. -/
def window (n : ℕ) (s : ℝ) : Op n := cfc (scalarWindow n) (aux n s)

/-- Every function on the finite real spectrum is continuous there. -/
theorem spectral_continuous (n : ℕ) (s : ℝ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ (aux n s)) := by
  rw [aux,lift_ordered (well_self n s)]
  exact (Set.finite_range _).continuousOn f

/-- The filter is self-adjoint. -/
theorem window_self (n : ℕ) (s : ℝ) : IsSelfAdjoint (window n s) :=
  IsSelfAdjoint.cfc

/-- The filter sends each eigenvector to a multiple determined by
its actual eigenvalue, even for a degenerate eigenspace. -/
theorem functional_apply (n : ℕ) (s : ℝ) (f : ℝ → ℝ) (v : Sector n) {e : ℝ}
    (he : aux n s v = e • v) : cfc f (aux n s) v = f e • v := by
  let g (x : ℝ) := (f x-f e)/(x-e)
  have ha : IsSelfAdjoint (aux n s) := lift_self (well_self _ _)
  have hh : cfc f (aux n s) - f e • (1 : Op n) =
      cfc g (aux n s)*(aux n s-e • (1 : Op n)) := by
    have hid : cfc (fun x : ℝ => x-e) (aux n s) = aux n s-e • (1 : Op n) := by
      rw [cfc_sub (fun x : ℝ => x) (fun _ => e),cfc_id' ℝ _ ha,cfc_const e _ ha,
        Algebra.algebraMap_eq_smul_one]
    rw [← hid,← cfc_mul _ _ _ (spectral_continuous n s g) (by fun_prop),
      ← Algebra.algebraMap_eq_smul_one,← cfc_const _ _ ha,
      ← cfc_sub _ _ _ (spectral_continuous n s f) continuousOn_const]
    apply cfc_congr
    intro x _
    by_cases hx : x=e
    · simp [hx,g]
    exact (div_mul_cancel₀ (f x-f e) (sub_ne_zero.mpr hx)).symm
  have hv := DFunLike.congr_fun hh v
  change cfc f (aux n s) v-f e • v = cfc g (aux n s) (aux n s v-e • v) at hv
  rw [he,sub_self,map_zero,sub_eq_zero] at hv
  exact hv

/-- The terminal filter is diagonal with the exact finite-size
cost at each layer. -/
theorem window_endpoint (v : Sector n) (i : Fin (n+1)) :
    window n 1 v i =
      (scalarWindow n (cost13 3 n i.val+penalty n i.val):ℂ)*v i := by
  let x := cost13 3 n i.val+penalty n i.val
  let e : Sector n := EuclideanSpace.single i 1
  have he : aux n 1 e = x • e := by
    apply WithLp.ofLp_injective
    funext j
    change aux n 1 e j = (x • e) j
    rw [show aux n 1 = lift (rightCost n) by simp [aux,well],rightCost,
      Trap.diagonal_apply,PiLp.smul_apply]
    by_cases h : j=i
    · simp [e,h,x,Complex.real_smul]
    · simp [e,EuclideanSpace.single,h]
  have ha := (window_self n 1).isSymmetric e v
  have hb : window n 1 e = scalarWindow n x • e := functional_apply n 1 _ e he
  change inner ℂ (window n 1 e) v = inner ℂ e (window n 1 v) at ha
  rw [hb,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal] at ha
  simpa only [e,EuclideanSpace.inner_single_left,map_one,one_mul] using ha.symm

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
