/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LatticeHam18.MainResults.Dyson.Lemma4
import Mathlib.Tactic.Abel

/-!
# Interaction-picture patching on overlapping lattice regions

For arXiv:1801.03922v4, Lemma 6 and Eqs. (6)–(8), the two interaction
Hamiltonians use the same sum of crossing terms. Strict locality and
separation remove any term meeting both outer regions. A termwise
Lieb–Robinson comparison supplies the bound on the difference between
the interaction-picture generators. The source Dyson result then gives
the claimed product error in operator norm.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.LatticeHam18

open Qatlib.Papers.LatticeHam18.MainResults.Model
open Qatlib.Papers.LatticeHam18.MainResults.Dyson
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

noncomputable section

variable {Site Q : Type} [Fintype Site] [DecidableEq Site] [Fintype Q] [DecidableEq Q]

/-- The supports inside the union that cross from the left region to the right region. -/
def boundarySupports (L R : Finset Site) : Finset (Finset Site) :=
  Finset.univ.filter fun X => X ⊆ L ∪ R ∧ ¬ X ⊆ L ∧ ¬ X ⊆ R

/-- Conjugate an observable by the source Schrödinger evolution at time `s`. -/
def interactionHam (K D : Matrix Q Q ℂ) (s : ℝ) : Matrix Q Q ℂ :=
  (staticEvolution K s)ᴴ * D * staticEvolution K s

private theorem subHam_hermitian {d : SiteMetric (Site := Site)} (h : LocalHam Site Q d)
    (S : Finset Site) : (h.subHam S).IsHermitian := by
  unfold LocalHam.subHam
  generalize Finset.univ.filter (fun X : Finset Site => X ⊆ S) = F
  induction F using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | insert X F hX ih => rw [Finset.sum_insert hX]; exact (h.herm X).add ih

private theorem boundary_split {d : SiteMetric (Site := Site)} (h : LocalHam Site Q d)
    (L R : Finset Site) (hDisj : Disjoint L R) (hEmpty : h.term ∅ = 0) :
    h.subHam (L ∪ R) = h.subHam L + h.subHam R + ∑ X ∈ boundarySupports L R, h.term X := by
  simp only [LocalHam.subHam, boundarySupports, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hL : X ⊆ L
  · have hUnion : X ⊆ L ∪ R := hL.trans Finset.subset_union_left
    by_cases hR : X ⊆ R
    · have hX : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        Finset.disjoint_left.mp hDisj (hL hx) (hR hx)
      subst X
      simp [hEmpty]
    · simp [hL, hR, hUnion]
  · by_cases hR : X ⊆ R
    · have hUnion : X ⊆ L ∪ R := hR.trans Finset.subset_union_right
      simp [hL, hR, hUnion]
    · by_cases hUnion : X ⊆ L ∪ R <;> simp [hL, hR, hUnion]

private theorem diameter_ge_pair {S : Type} (d : SiteMetric (Site := S)) (X : Finset S)
    {a c : S} (ha : a ∈ X) (hc : c ∈ X) : d a c ≤ diam d X := by
  have hX : X.Nonempty := ⟨a, ha⟩
  simp only [diam, hX, ↓reduceDIte]
  exact (Finset.le_sup' (f := fun y => d a y) hc).trans
    (Finset.le_sup' (f := fun x => X.sup' hX (fun y => d x y)) ha)

private theorem overlap_join {d : SiteMetric (Site := Site)} (h : LocalHam Site Q d)
    (A B C : Finset Site) (hDisj : Disjoint (A ∪ B) C)
    (hGap : ∀ a ∈ A, ∀ c ∈ C, 1 < d a c) :
    h.subHam (A ∪ B ∪ C) + h.subHam B = h.subHam (A ∪ B) + h.subHam (B ∪ C) := by
  simp only [LocalHam.subHam, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  have hRight (hx : X ⊆ B ∪ C) : X ⊆ A ∪ B ∪ C :=
    hx.trans (Finset.union_subset_union Finset.subset_union_right Finset.Subset.rfl)
  have hLeft (hx : X ⊆ A ∪ B) : X ⊆ A ∪ B ∪ C :=
    hx.trans Finset.subset_union_left
  have hMiddle (hx : X ⊆ B) : X ⊆ A ∪ B ∧ X ⊆ B ∪ C :=
    ⟨hx.trans Finset.subset_union_right, hx.trans Finset.subset_union_left⟩
  by_cases hAB : X ⊆ A ∪ B
  · by_cases hBC : X ⊆ B ∪ C
    · have hB : X ⊆ B := by
        intro x hx
        rcases Finset.mem_union.mp (hBC hx) with hB | hC
        · exact hB
        · exact (Finset.disjoint_left.mp hDisj (hAB hx) hC).elim
      simp only [hAB, hBC, hB, hLeft hAB, ite_true]
    · have hB : ¬ X ⊆ B := fun hx => hBC (hMiddle hx).2
      simp only [hAB, hBC, hB, hLeft hAB, ite_true, ite_false, add_zero]
  · have hB : ¬ X ⊆ B := fun hx => hAB (hMiddle hx).1
    by_cases hBC : X ⊆ B ∪ C
    · simp only [hAB, hBC, hB, hRight hBC, ite_true, ite_false, add_zero, zero_add]
    · by_cases hABC : X ⊆ A ∪ B ∪ C
      · obtain ⟨a, ha, haBC⟩ := Finset.not_subset.mp hBC
        obtain ⟨c, hc, hcAB⟩ := Finset.not_subset.mp hAB
        have haA : a ∈ A := by
          rcases Finset.mem_union.mp (hABC ha) with haAB | haC
          · exact (Finset.mem_union.mp haAB).resolve_right (fun hb =>
              haBC (Finset.mem_union_left _ hb))
          · exact (haBC (Finset.mem_union_right _ haC)).elim
        have hcC : c ∈ C := (Finset.mem_union.mp (hABC hc)).resolve_left hcAB
        have hTerm : h.term X = 0 := (h.strictly_local X).resolve_right <| fun hdiam =>
          (not_le_of_gt (hGap a haA c hcC)) ((diameter_ge_pair d X ha hc).trans hdiam)
        simp only [hAB, hBC, hB, hTerm, ite_self]
      · simp only [hAB, hBC, hB, hABC, ite_false]

private theorem static_unitary (H : Matrix Q Q ℂ) (hH : H.IsHermitian) (s : ℝ) :
    staticEvolution H s ∈ Matrix.unitaryGroup Q ℂ :=
  ordered_evolution_hermitian_unitary Q (fun _ => H) continuous_const (fun _ => hH) 0 s

private theorem static_continuous (H : Matrix Q Q ℂ) : Continuous (staticEvolution H) :=
  continuous_iff_continuousAt.mpr fun s =>
    (orderedEvolution_hasDerivAt (fun _ => Complex.I • H) continuous_const 0 s).continuousAt

private theorem static_add {H K : Matrix Q Q ℂ} (h : Commute H K) (s : ℝ) :
    staticEvolution (H + K) s = staticEvolution H s * staticEvolution K s := by
  let F : Matrix Q Q ℂ → ℝ → Matrix Q Q ℂ :=
    Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution
  have hExp (D : Matrix Q Q ℂ) : staticEvolution D s = F (Complex.I • D) s :=
    (Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel.evolution_eq_ordered _ _).symm
  rw [hExp, hExp, hExp]
  change NormedSpace.exp ((-s) • (Complex.I • (H + K))) = _
  rw [smul_add, smul_add]
  exact Matrix.exp_add_of_commute _ _
    ((((h.smul_left Complex.I).smul_right Complex.I).smul_left (-s)).smul_right (-s))

private theorem interaction_continuous (K D : Matrix Q Q ℂ) :
    Continuous (interactionHam K D) :=
  (((static_continuous K).matrix_conjTranspose.mul continuous_const).mul (static_continuous K))

private theorem interaction_hermitian (K D : Matrix Q Q ℂ) (hD : D.IsHermitian) (s : ℝ) :
    (interactionHam K D s).IsHermitian := by
  show (interactionHam K D s)ᴴ = _
  simp only [interactionHam, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hD.eq, mul_assoc]

private theorem interaction_evolution {H K D : Matrix Q Q ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (hDiff : H - K = D) (s : ℝ) :
    evolution (interactionHam K D) s = (staticEvolution K s)ᴴ * staticEvolution H s := by
  have hunique :=
    (lemma4_i_dyson_equation (fun _ => H) (fun _ => K) continuous_const continuous_const
      (fun _ => hH) (fun _ => hK)).2.2
  have hEq := hunique (evolution (interactionHam K D)) (orderedEvolution_self _ _) (by
    intro v
    have hDer : HasDerivAt (evolution (interactionHam K D))
        (-(Complex.I • interactionHam K D v * evolution (interactionHam K D) v)) v :=
      orderedEvolution_hasDerivAt (fun u => Complex.I • interactionHam K D u)
        ((interaction_continuous K D).const_smul Complex.I) 0 v
    simpa only [hDiff, interactionHam, staticEvolution] using hDer)
  exact congrFun hEq s

/-- If each crossing term satisfies the interaction-picture comparison in Eq. (8), the three
overlap propagators approximate the actual full-region propagator. The bound is explicit in time,
the uniform decay factor, and the source sum of crossing-term norms. -/
theorem overlap_patching_bound {d : SiteMetric (Site := Site)} (h : LocalHam Site Q d)
    (A B C : Finset Site) (hDisj : Disjoint (A ∪ B) C) (hEmpty : h.term ∅ = 0)
    (hGap : ∀ a ∈ A, ∀ c ∈ C, 1 < d a c)
    (hCommLeft : Commute (h.subHam (A ∪ B)) (h.subHam C))
    (hCommMiddle : Commute (h.subHam B) (h.subHam C))
    (t decay : ℝ) (ht : 0 ≤ t)
    (hLR : ∀ X ∈ boundarySupports (A ∪ B) C, ∀ s ∈ Set.Icc 0 t,
      ‖interactionHam (h.subHam (A ∪ B) + h.subHam C) (h.term X) s -
        interactionHam (h.subHam B + h.subHam C) (h.term X) s‖ ≤ decay * ‖h.term X‖) :
    ‖staticEvolution (h.subHam (A ∪ B)) t * (staticEvolution (h.subHam B) t)ᴴ *
      staticEvolution (h.subHam (B ∪ C)) t - staticEvolution (h.subHam (A ∪ B ∪ C)) t‖ ≤
      t * (decay * ∑ X ∈ boundarySupports (A ∪ B) C, ‖h.term X‖) := by
  let K₁ := h.subHam (A ∪ B) + h.subHam C
  let K₂ := h.subHam B + h.subHam C
  let D := ∑ X ∈ boundarySupports (A ∪ B) C, h.term X
  have hK₁ : K₁.IsHermitian := (subHam_hermitian h _).add (subHam_hermitian h _)
  have hK₂ : K₂.IsHermitian := (subHam_hermitian h _).add (subHam_hermitian h _)
  have hD₁ : h.subHam (A ∪ B ∪ C) - K₁ = D := by
    rw [sub_eq_iff_eq_add, add_comm D K₁]
    exact boundary_split h (A ∪ B) C hDisj hEmpty
  have hD₂ : h.subHam (B ∪ C) - K₂ = D := by
    have hj := overlap_join h A B C hDisj hGap
    rw [← hD₁, sub_eq_sub_iff_add_eq_add]
    dsimp only [K₁, K₂]
    calc
      _ = (h.subHam (A ∪ B) + h.subHam (B ∪ C)) + h.subHam C := by abel
      _ = _ := by rw [← hj]; abel
  have hD : D.IsHermitian := hD₁ ▸ (subHam_hermitian h _).sub hK₁
  have hδ (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      ‖interactionHam K₂ D s - interactionHam K₁ D s‖ ≤
        decay * ∑ X ∈ boundarySupports (A ∪ B) C, ‖h.term X‖ := by
    rw [norm_sub_rev]
    simp only [D, interactionHam, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun X hX => hLR X hX s hs
  have hNorm := lemma4_ii_norm_bound (interactionHam K₂ D) (interactionHam K₁ D)
    (interaction_continuous K₂ D) (interaction_continuous K₁ D)
    (interaction_hermitian K₂ D hD) (interaction_hermitian K₁ D hD) _ t ht hδ
  rw [interaction_evolution (subHam_hermitian h _) hK₂ hD₂,
    interaction_evolution (subHam_hermitian h _) hK₁ hD₁] at hNorm
  have hLeftCancel : staticEvolution K₁ t *
      ((staticEvolution K₁ t)ᴴ * staticEvolution (h.subHam (A ∪ B ∪ C)) t) =
      staticEvolution (h.subHam (A ∪ B ∪ C)) t := by
    have hCancel : staticEvolution K₁ t * (staticEvolution K₁ t)ᴴ = 1 :=
      (static_unitary K₁ hK₁ t).2
    rw [← mul_assoc, hCancel, one_mul]
  have hPatch : staticEvolution K₁ t *
      ((staticEvolution K₂ t)ᴴ * staticEvolution (h.subHam (B ∪ C)) t) =
      staticEvolution (h.subHam (A ∪ B)) t * (staticEvolution (h.subHam B) t)ᴴ *
        staticEvolution (h.subHam (B ∪ C)) t := by
    dsimp only [K₁, K₂]
    rw [static_add hCommLeft, static_add hCommMiddle, Matrix.conjTranspose_mul]
    have hCancel : staticEvolution (h.subHam C) t * (staticEvolution (h.subHam C) t)ᴴ = 1 :=
      (static_unitary (h.subHam C) (subHam_hermitian h C) t).2
    calc
      _ = staticEvolution (h.subHam (A ∪ B)) t *
          (staticEvolution (h.subHam C) t * (staticEvolution (h.subHam C) t)ᴴ) *
          ((staticEvolution (h.subHam B) t)ᴴ * staticEvolution (h.subHam (B ∪ C)) t) := by
        simp only [mul_assoc]
      _ = _ := by simp only [hCancel, mul_one, mul_assoc]
  rw [← hPatch, ← hLeftCancel, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (static_unitary K₁ hK₁ t)]
  exact hNorm

end

end Qatlib.Papers.LatticeHam18
