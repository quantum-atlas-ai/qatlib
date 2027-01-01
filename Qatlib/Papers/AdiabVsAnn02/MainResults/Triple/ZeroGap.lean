/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local polynomial example has zero ordered gap at the actual endpoint
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Annealing Finset Matrix Coherent Tunneling

namespace Example
variable {n w : ℕ} {u d s : ℝ}

open WeightSector

private theorem diagonal_tie {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ha : A.IsHermitian) {f : ι → ℝ} (he : A = diagonal f)
    (hp : ∀ i, 0 ≤ f i) {i j : ι} (hij : i ≠ j) (hi : f i = 0) (hj : f j = 0) :
    lowTwoGapD A ha = 0 := by
  subst A
  have hc : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,hij⟩
  let e (i : ι) : ι → ℝ := Pi.single i 1
  have hu (k : ι) : ∑ z, (e k z)^2 = 1 := by simp [e,Pi.single_apply]
  have hm (k : ι) : mean (e k) (diagonal f) = f k := by
    simp [mean_diag,e,Pi.single_apply]
  have ho : e i ⬝ᵥ e j = 0 := by simp [e,hij.symm]
  have hg : Ground (diagonal f) (e i) := by
    refine ⟨hu i,fun v _ => ?_⟩
    rw [hm,hi,mean_diag]
    exact sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hp z)
  have h := pair_bound ha hc hg (hu i) (hu j) ho
  rw [hm,hm,hi,hj] at h
  exact le_antisymm (by linarith only [h]) (lowTwoGapD_nonneg _ _)

/-- Both weights zero and one minimize the finite cost. -/
theorem two_minima (n : ℕ) : cost n 0 = 0 ∧ cost n 1 = 0 ∧ ∀ w, 0 ≤ cost n w := by
  exact ⟨by simp [cost,count],by simp [cost,count],fun w => Nat.cast_nonneg _⟩

/-- Hermiticity of the path in the invariant weight sector. -/
theorem herm (n : ℕ) (d s : ℝ) : (reduced n (cost n) d s).IsHermitian :=
  ((unitDriver_isHermitian n).smul (k := d) (by simp [IsSelfAdjoint]) |>.smul
    (k := 1-s) (by simp [IsSelfAdjoint])).add
      ((Matrix.isHermitian_diagonal _).smul (k := s) (by simp [IsSelfAdjoint]))

/-- Gap between the first two ordered levels, without suppressing a
multiplicity at the bottom. -/
def gap (n : ℕ) (d s : ℝ) := lowTwoGapD (reduced n (cost n) d s) (herm n d s)

/-- The two lowest ordered energies in the symmetric sector agree at
the endpoint for any choice of transverse multiplier. -/
theorem zero_gap (hn : 0 < n) (d : ℝ) : gap n d 1 = 0 := by
  obtain ⟨h₀,h₁,hp⟩ := two_minima n
  let j : Fin (n+1) := ⟨1,by omega⟩
  have hj : (0 : Fin (n+1)) ≠ j := by intro h; exact zero_ne_one (congrArg Fin.val h)
  exact diagonal_tie (herm n d 1) (f := fun i => cost n i.val) (by simp [reduced])
    (fun i => hp _) hj h₀ h₁

/-- The same conclusion holds on the full string space. -/
theorem whole_zero (hn : 0 < n) (d : ℝ) :
    lowTwoGapD (full n (cost n) d 1) (hermitian _ _ _ _) = 0 := by
  obtain ⟨h₀,h₁,hp⟩ := two_minima n
  let i : Fin n := ⟨0,hn⟩
  let z : Bits n := fun _ => false
  let y := Annealing.flip i z
  have hz : hammingWeight z = 0 := by simp [hammingWeight,z,bitToNat]
  have hy : hammingWeight y = 1 := by
    have hw := flip_weight i z
    rw [hz] at hw
    simpa [y,z,bitToNat] using hw
  have hne : z ≠ y := by intro h; rw [h,hy] at hz; contradiction
  exact diagonal_tie (hermitian n (cost n) d 1) (f := fun x => cost n (hammingWeight x))
    (by simp [full,diagonalCost]) (fun x => hp _) hne (by rw [hz,h₀]) (by rw [hy,h₁])

end Example

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
