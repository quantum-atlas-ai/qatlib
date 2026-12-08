/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryTailReadout

@[expose] public section

/-!
# Accepted states for the physical shape measurement

In [AharonovEtAl2007Adiabatic], §4.5, the late legal shapes
are disjoint physical outcomes. Retaining their shape labels
lets the active rows be decoded while preserving the branch
probabilities, including for the actual evolved state.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The acceptable shape labels form the finite interval from the cutoff onward. -/
abbrev LateTimes {n R : ℕ} (k : Fin (clockLength n R + 1)) :=
  {t : Fin (clockLength n R + 1) // k ≤ t}

/-- The decoded coordinates store logical data first and the measured shape second. -/
abbrev AcceptedBasis {n R : ℕ} (k : Fin (clockLength n R + 1)) :=
  CompBasis n × LateTimes k

/-- The actual physical word of a given decoded accepted coordinate. -/
def acceptedWord {n R : ℕ} {k : Fin (clockLength n R + 1)}
    (a : AcceptedBasis k) : Basis n R :=
  placeBits (clockShape a.2.val) a.1

/-- The physical late shape map never conflates distinct accepted coordinates. -/
theorem accepted_word_injective {n R : ℕ} {k : Fin (clockLength n R + 1)} (hn : 0 < n) :
    Function.Injective (acceptedWord (k := k)) := by
  rintro ⟨x, t⟩ ⟨y, u⟩ h
  change placeBits (clockShape t.val) x = placeBits (clockShape u.val) y at h
  have hs := congrArg shapeOf h
  simp only [shape_place_bits] at hs
  have ht : t = u := Subtype.ext (clock_shape_injective hn hs)
  subst u
  have hx : x = y := (shapeFiberEquiv (clock_shape_legal hn t.val)).injective (Subtype.ext h)
  subst y
  rfl

/-- The accepted words are precisely the physical words with one of the late shapes. -/
def acceptedWordEquiv {n R : ℕ} (hn : 0 < n) (k : Fin (clockLength n R + 1)) :
    AcceptedBasis k ≃ {w : Basis n R // ∃ t : LateTimes k, shapeOf w = clockShape t.val} :=
  Equiv.ofBijective
    (fun a => ⟨acceptedWord a, ⟨a.2, shape_place_bits _ _⟩⟩)
    ⟨fun _ _ h => accepted_word_injective hn (congrArg Subtype.val h), by
      intro w
      obtain ⟨t, ht⟩ := w.property
      obtain ⟨x, hx⟩ := (shapeFiberEquiv (clock_shape_legal hn t.val)).surjective ⟨w.val, ht⟩
      refine ⟨(x, t), Subtype.ext ?_⟩
      change placeBits (clockShape t.val) x = w.val
      exact congrArg (fun z : {w : Basis n R // shapeOf w = clockShape t.val} => z.val) hx⟩

/-- The unnormalized post-measurement amplitudes with accepted shape labels retained. -/
def geometryAcceptVector {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R)) :
    Vector (AcceptedBasis k) :=
  fun a => ψ (acceptedWord a)

/-- Its squared norm is the Born probability of the union of the late shapes. -/
theorem geometry_accept_born {n R : ℕ} (hn : 0 < n) (k : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) :
    normSq (geometryAcceptVector k ψ) =
      ∑ w : Basis n R, if ∃ t : LateTimes k, shapeOf w = clockShape t.val
        then Complex.normSq (ψ w) else 0 := by
  classical
  let P := fun w : Basis n R => ∃ t : LateTimes k, shapeOf w = clockShape t.val
  change (∑ a : AcceptedBasis k, Complex.normSq (ψ (acceptedWord a))) =
    ∑ w : Basis n R, if P w then Complex.normSq (ψ w) else 0
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact Fintype.sum_equiv (acceptedWordEquiv hn k) _ _ (fun _ => rfl)

/-- Summing successful shape branches yields the same physical success probability. -/
theorem geometry_accept_branch_sum {n R : ℕ} (hn : 0 < n) (k : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) :
    normSq (geometryAcceptVector k ψ) = ∑ t ∈ Finset.Ici k, normSq (geometryShapeProjector t *ᵥ ψ) := by
  classical
  simp only [geometry_shape_born hn]
  change (∑ a : AcceptedBasis k, Complex.normSq (ψ (acceptedWord a))) =
    ∑ t ∈ Finset.Ici k, ∑ x : CompBasis n, Complex.normSq (ψ (placeBits (clockShape t) x))
  rw [Fintype.sum_prod_type_right]
  let f (t : Fin (clockLength n R + 1)) := ∑ x : CompBasis n, Complex.normSq (ψ (placeBits (clockShape t) x))
  change (∑ t : LateTimes k, f t.val) = ∑ t ∈ Finset.Ici k, f t
  have he : Finset.univ.filter (fun t => k ≤ t) = Finset.Ici k := by
    ext t
    simp
  rw [← he, ← Finset.sum_subtype_eq_sum_filter (f := f), Finset.subtype_univ]

/-- Keeping and decoding late outcomes cannot increase the original squared norm. -/
theorem geometry_accept_norm_le {n R : ℕ} (hn : 0 < n) (k : Fin (clockLength n R + 1))
    (ψ : Vector (Basis n R)) : normSq (geometryAcceptVector k ψ) ≤ normSq ψ := by
  classical
  rw [geometry_accept_born hn]
  exact Finset.sum_le_sum (fun _ _ => by split; exact le_rfl; exact Complex.normSq_nonneg _)

/-- Decoding the accepted amplitudes cannot increase Euclidean error. -/
theorem geometry_accept_dist_le {n R : ℕ} (hn : 0 < n) (k : Fin (clockLength n R + 1))
    (ψ φ : Vector (Basis n R)) : l2Dist (geometryAcceptVector k ψ) (geometryAcceptVector k φ) ≤ l2Dist ψ φ := by
  unfold l2Dist
  exact Real.sqrt_le_sqrt (geometry_accept_norm_le hn k (ψ - φ))

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
