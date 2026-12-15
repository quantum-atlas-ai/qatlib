/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.PgmFrame
public import Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conditional support and ensemble weights for the hidden-shift PGM

[ChildsVanDam2007HiddenShift], fixed arXiv preprint pp. 5 and 7, Eqs. (12)–(13)
and (21)–(24). The previous query source gives the physical Fourier blocks,
and their actual fibre basis gives the normalization weights and measurement
support. The inverse-root sandwich and the full optimizer remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.QuditTeleport.TeleportCore (conj_stdAddChar sum_stdAddChar_mul)
open Matrix
open scoped Matrix BigOperators

section

variable {N : ℕ} [NeZero N] {B : Type} [Fintype B]

omit [NeZero N] [Fintype B] in
/-- All amplitudes of the solution-fibre vectors are real. -/
theorem fibre_ket_conj (f : B → ZMod N) (w : ZMod N) (b : B) :
    star (pgmFibreKet f w b) = pgmFibreKet f w b := by
  by_cases h : f b = w <;> simp [pgmFibreKet, h]

omit [Fintype B] in
/-- The Fourier analysis Gram matrix has entries within a shared residue fibre only. -/
theorem pgm_support_gram_entry (f : B → ZMod N) (p q : B) :
    ((pgmAnalysis f)ᴴ * pgmAnalysis f) p q =
      if f p = f q then pgmFibreKet f (f p) p * pgmFibreKet f (f q) q else 0 := by
  let r : ℂ := ↑((Real.sqrt (N:ℝ))⁻¹)
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hrN : r*r*(N:ℂ) = 1 := by
    have hh : ((Real.sqrt (N:ℝ))⁻¹)*((Real.sqrt (N:ℝ))⁻¹)*(N:ℝ) = 1 := by
      rw [← pow_two, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    dsimp only [r]
    exact_mod_cast hh
  rw [Matrix.mul_apply]
  change (∑ j : ZMod N, star (star (pgmFrameKet f j p))*star (pgmFrameKet f j q)) = _
  simp only [star_star]
  have hterm (j : ZMod N) :
      pgmFrameKet f j p * star (pgmFrameKet f j q) =
        (r*r*pgmFibreKet f (f p) p*pgmFibreKet f (f q) q) *
          ZMod.stdAddChar ((f p-f q)*j) := by
    simp only [pgmFrameKet, pgm_scaled_entry, star_mul, fibre_ket_conj]
    have harg : (f p-f q)*j = f p*j + -(j*f q) := by ring
    rw [harg, AddChar.map_add_eq_mul]
    simp only [Complex.star_def, conj_stdAddChar, Complex.conj_ofReal]
    dsimp only [r]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases h : f p = f q
  · rw [h, sub_self, ite_eq_left rfl, ite_eq_left rfl]
    linear_combination (norm := ring) pgmFibreKet f (f q) p*pgmFibreKet f (f q) q*hrN
  · simp [sub_eq_zero, h]

omit [Fintype B] in
/-- The sum of the conditional rank-one effects equals the exact fibre support matrix. -/
theorem pgm_sum_effects_support (f : B → ZMod N) :
    (∑ j : ZMod N, outerProduct (pgmFrameKet f j)) =
      ∑ w : ZMod N, outerProduct (pgmFibreKet f w) := by
  ext p q
  calc
    _ = ((pgmAnalysis f)ᴴ * pgmAnalysis f) p q := by
      simp only [Matrix.sum_apply, outerProduct_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        pgmAnalysis, star_star]
      simp only [Complex.star_def]
    _ = _ := by
      rw [pgm_support_gram_entry, Matrix.sum_apply]
      rw [Finset.sum_eq_single (f p)]
      · rw [outerProduct_apply]
        change _ = pgmFibreKet f (f p) p * star (pgmFibreKet f (f p) q)
        rw [fibre_ket_conj]
        by_cases h : f p = f q
        · simp [h]
        · rw [ite_eq_right h]
          simp [pgmFibreKet, Ne.symm h]
      · intro w _ hw
        simp [outerProduct_apply, pgmFibreKet, hw.symm]
      · simp

end

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Foundations.PureStateMath (Normalized)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open Qatlib.Foundations.PureStateMath.Reflection
  (outerProduct outerProduct_apply isOrthogonalProjector_outerProduct)
open Matrix
open scoped Matrix BigOperators

section

variable {N : ℕ} [NeZero N] {B : Type} [Fintype B]

omit [NeZero N] in
/-- A point with the specified value forces a nonempty underlying fibre. -/
theorem pgm_count_pos (f : B → ZMod N) (b : B) :
    0 < pgmFibreCount f (f b) := by
  exact Nat.card_pos_iff.mpr ⟨⟨⟨b,rfl⟩⟩, inferInstance⟩

omit [NeZero N] in
/-- The rank-one matrix of an empty fibre is zero. -/
theorem pgm_empty_outer (f : B → ZMod N) (w : ZMod N) (hw : pgmFibreCount f w = 0) :
    outerProduct (pgmFibreKet f w) = 0 := by
  have hoff (b : B) : f b ≠ w := fun h => by
    have hpos := pgm_count_pos f b
    rw [h,hw] at hpos
    exact (lt_irrefl 0) hpos
  ext p q
  simp [outerProduct_apply, pgmFibreKet, hoff]

omit [NeZero N] in
/-- Distinct fibre projectors multiply to zero because each basis term has disjoint support. -/
theorem pgm_cross_outer (f : B → ZMod N) (w v : ZMod N) (hne : w ≠ v) :
    outerProduct (pgmFibreKet f w)*outerProduct (pgmFibreKet f v) = 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : f b = w
  · have hv : f b ≠ v := fun he => hne (hb.symm.trans he)
    simp [outerProduct_apply, pgmFibreKet, hv]
  · simp [outerProduct_apply, pgmFibreKet, hb]

omit [NeZero N] in
/-- Every summand is an orthogonal projector, with the empty summand equal to zero. -/
theorem pgm_fibre_projector (f : B → ZMod N) (w : ZMod N) :
    IsOrthogonalProjector (outerProduct (pgmFibreKet f w)) := by
  by_cases hw : pgmFibreCount f w = 0
  · rw [pgm_empty_outer f w hw]
    exact ⟨mul_zero _, star_zero _⟩
  · have hn : Normalized (pgmFibreKet f w) := by
      change (∑ b, ‖pgmFibreKet f w b‖^2) = 1
      rw [pgm_fibre_sq_mass f w, ite_eq_right hw]
    exact isOrthogonalProjector_outerProduct hn

/-- The support projector is the sum of exact solution-fibre projectors. -/
def pgmSupport (f : B → ZMod N) : Matrix B B ℂ :=
  ∑ w : ZMod N, outerProduct (pgmFibreKet f w)

/-- The actual support matrix is a Hermitian idempotent. -/
theorem pgm_support_projector (f : B → ZMod N) :
    IsOrthogonalProjector (pgmSupport f) := by
  unfold pgmSupport
  constructor
  · change (∑ w, outerProduct (pgmFibreKet f w)) * (∑ w, outerProduct (pgmFibreKet f w)) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single w]
    · exact (pgm_fibre_projector f w).1
    · intro v _ hv
      exact pgm_cross_outer f w v (Ne.symm hv)
    · simp
  · change star (∑ w, outerProduct (pgmFibreKet f w)) = _
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro w _
    exact (pgm_fibre_projector f w).2

end

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.QuditTeleport.TeleportCore (sum_stdAddChar_mul)
open Matrix
open scoped Matrix BigOperators

section

variable {N : ℕ} [NeZero N] {B : Type} [Fintype B]

/-- The common-frequency block of Eq. (6), with the actual scalar density weight. -/
def sourceBlockDensity (weight : ℂ) (f : B → ZMod N) (s : ZMod N) : Matrix B B ℂ :=
  Matrix.of fun p q => weight * ZMod.stdAddChar (s*(f p-f q))

/-- The eigenweight of the source's normalization matrix at each fibre is N times
the block scale times the actual fibre cardinality. -/
theorem pgm_ensemble_sum (weight : ℂ) (f : B → ZMod N) :
    (∑ s : ZMod N, sourceBlockDensity weight f s) =
      ∑ w : ZMod N, ((N:ℂ)*weight*(pgmFibreCount f w:ℂ)) •
        outerProduct (pgmFibreKet f w) := by
  ext p q
  simp only [Matrix.sum_apply, sourceBlockDensity, Matrix.of_apply]
  rw [← Finset.mul_sum]
  have heq (s : ZMod N) : s*(f p-f q) = (f p-f q)*s := mul_comm _ _
  simp_rw [heq]
  rw [sum_stdAddChar_mul, Finset.sum_eq_single (f p)]
  · by_cases h : f p = f q
    · have hcount : 0 < (pgmFibreCount f (f q):ℝ) := by exact_mod_cast pgm_count_pos f q
      let r : ℂ := ↑((Real.sqrt (pgmFibreCount f (f q):ℝ))⁻¹)
      have hr : ((pgmFibreCount f (f q):ℕ):ℂ)*r*r = 1 := by
        have hR : (pgmFibreCount f (f q):ℝ) * (Real.sqrt (pgmFibreCount f (f q):ℝ))⁻¹ *
            (Real.sqrt (pgmFibreCount f (f q):ℝ))⁻¹ = 1 := by
          rw [mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hcount.le, mul_inv_cancel₀ hcount.ne']
        dsimp only [r]
        exact_mod_cast hR
      rw [h, sub_self, ite_eq_left rfl, Matrix.smul_apply, outerProduct_apply]
      simp only [pgmFibreKet, h, ite_true, Complex.conj_ofReal, smul_eq_mul]
      change weight * (N:ℂ) = (N:ℂ)*weight*(pgmFibreCount f (f q):ℂ)*(r*r)
      linear_combination (norm := ring) -weight*(N:ℂ)*hr
    · rw [ite_eq_right (sub_ne_zero.mpr h), mul_zero, Matrix.smul_apply, outerProduct_apply]
      simp [pgmFibreKet, Ne.symm h]
  · intro w _ hw
    simp [Matrix.smul_apply, outerProduct_apply, pgmFibreKet, Ne.symm hw]
  · simp

end

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address)
open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity (fourierCopies fourierCopies_apply)
open Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks (solutionVector)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot solCount)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open Matrix
open scoped BigOperators Matrix

/-- The measurement fibre basis equals the source's earlier actual density-expansion basis. -/
theorem pgm_fibre_eq_solution {N M k : ℕ} (x : Fin k → ZMod N) (w : ZMod N) :
    pgmFibreKet (boxDot N M k x) w = solutionVector (M:=M) x w := by
  funext b
  simp only [pgmFibreKet, pgmFibreCount, solutionVector, solCount, Complex.ofReal_inv]

/-- The generic common-frequency density kernel is literally the actual queried Eq. (6) block. -/
theorem pgm_actual_frequency_block {M N : ℕ} [NeZero M] [NeZero N]
    {A : Type} [AddGroup A] [Fintype A] [DecidableEq A]
    (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b+1<M) (x : ZMod N),
      f (⟨b, by omega⟩,x) = f (⟨b+1,hb⟩,x+s))
    (inj : Function.Injective (fun x => f (⟨0,NeZero.pos M⟩,x)))
    (k : ℕ) (x : Fin k → ZMod N) (p q : Fin k → Fin M) :
    fourierCopies f k (fun i => (p i,x i)) (fun i => (q i,x i)) =
      sourceBlockDensity (((M:ℂ)*N)^k)⁻¹ (boxDot N M k x) s p q := by
  rw [fourierCopies_apply s f step inj]
  simp [sourceBlockDensity]

/-- The normalization operator of Eq. (12) is reproduced in each actual queried frequency
block with precisely the cardinality weights of the locked solution-fibre basis. -/
theorem pgm_actual_ensemble_sum {M N : ℕ} [NeZero M] [NeZero N]
    {A : Type} [AddGroup A] [Fintype A] [DecidableEq A]
    (queryFamily : ZMod N → Address M N → A)
    (step : ∀ (s : ZMod N) (b : ℕ) (hb : b+1<M) (x : ZMod N),
      queryFamily s (⟨b, by omega⟩,x) = queryFamily s (⟨b+1,hb⟩,x+s))
    (inj : ∀ s, Function.Injective (fun x => queryFamily s (⟨0,NeZero.pos M⟩,x)))
    (k : ℕ) (x : Fin k → ZMod N) (p q : Fin k → Fin M) :
    (∑ s : ZMod N, fourierCopies (queryFamily s) k (fun i => (p i,x i)) (fun i => (q i,x i))) =
      (∑ w : ZMod N, ((N:ℂ) * (((M:ℂ)*N)^k)⁻¹ * (solCount N M k x w:ℂ)) •
        outerProduct (solutionVector x w)) p q := by
  simp_rw [pgm_actual_frequency_block _ _ (step _) (inj _) k x p q]
  have h := congrArg (fun A : Matrix (Fin k → Fin M) (Fin k → Fin M) ℂ => A p q)
    (pgm_ensemble_sum ((((M:ℂ)*N)^k)⁻¹) (boxDot N M k x))
  simpa only [Matrix.sum_apply, pgmFibreCount, solCount, pgm_fibre_eq_solution] using h

/-- The ranks in the source's Eq. (13) measurement live on the very same conditional subspace. -/
theorem pgm_actual_support {N M k : ℕ} [NeZero N] (x : Fin k → ZMod N) :
    (∑ j : ZMod N, outerProduct (pgmFrameKet (boxDot N M k x) j)) =
       ∑ w : ZMod N, outerProduct (solutionVector x w) ∧
     IsOrthogonalProjector (∑ w : ZMod N, outerProduct (solutionVector (M:=M) x w)) := by
  constructor
  · simpa only [pgm_fibre_eq_solution] using pgm_sum_effects_support (boxDot N M k x)
  · simpa only [pgmSupport, pgm_fibre_eq_solution] using pgm_support_projector (boxDot N M k x)

end Qatlib.Papers.GenHidShift05

namespace Qatlib.Papers.GenHidShift05

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address)
open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity (fourierCopies)
open Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks (solutionVector)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot solCount)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open Matrix
open scoped BigOperators Matrix

/-- The source's actual queried normalization operator and the projector sum of its
conditional rank-one effects. -/
def SourcePgmSupport : Prop :=
  (∀ (M N k : ℕ) (_ : NeZero N) (x : Fin k → ZMod N),
    (∑ j : ZMod N, outerProduct (pgmFrameKet (boxDot N M k x) j)) =
      ∑ w : ZMod N, outerProduct (solutionVector (M:=M) x w) ∧
    IsOrthogonalProjector (∑ w : ZMod N, outerProduct (solutionVector (M:=M) x w))) ∧
  (∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N)
    (A : Type) (_ : AddGroup A) (_ : Fintype A) (_ : DecidableEq A)
    (queryFamily : ZMod N → Address M N → A),
    (∀ (s : ZMod N) (b : ℕ) (hb : b+1<M) (x : ZMod N),
      queryFamily s (⟨b, by omega⟩,x) = queryFamily s (⟨b+1,hb⟩,x+s)) →
    (∀ s, Function.Injective (fun x => queryFamily s (⟨0,NeZero.pos M⟩,x))) →
    ∀ (k : ℕ) (x : Fin k → ZMod N) (p q : Fin k → Fin M),
      (∑ s : ZMod N, fourierCopies (queryFamily s) k (fun i => (p i,x i)) (fun i => (q i,x i))) =
        (∑ w : ZMod N, ((N:ℂ)*(((M:ℂ)*N)^k)⁻¹*(solCount N M k x w:ℂ)) •
          outerProduct (solutionVector x w)) p q)

/-- The actual queried Fourier states give the boxed Eq. (12) weights and the Eq. (13)
conditional effects sum to their physical support projector. -/
theorem source_pgm_support : SourcePgmSupport := by
  refine ⟨?_, ?_⟩
  · intro M N k _ x
    exact pgm_actual_support (M:=M) x
  · intro M N _ _ A _ _ _ queryFamily step inj
    exact pgm_actual_ensemble_sum queryFamily step inj

end Qatlib.Papers.GenHidShift05
