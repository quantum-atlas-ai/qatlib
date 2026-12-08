/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryEvolution
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPrintedGap

@[expose] public section

/-!
# Ground states required by the geometrical adiabatic computation

[AharonovEtAl2007Adiabatic], Definition 2.2 and Theorem 4.1,
require unique endpoint ground states and an initial product
state. The corrected physical path has a positive gap throughout,
and the actual initial history is a single lattice product word.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The actual time-zero vector is the computational product word of the initial physical shape. -/
theorem geometry_initial_product {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    geometryGamma hn C (0 : Fin (clockLength n R + 1)) (fun _ => 0) =
      basisKet (placeBits (clockShape (0 : Fin (clockLength n R + 1))) (fun _ => 0)) := by
  classical
  let t : Fin (clockLength n R + 1) := 0
  let z : CompBasis n := fun _ => 0
  change geometryGamma hn C t z = basisKet (placeBits (clockShape t) z)
  funext w
  by_cases hw : shapeOf w = clockShape t
  · let e := shapeFiberEquiv (clock_shape_legal hn t)
    let x := e.symm ⟨w, hw⟩
    have hword : placeBits (clockShape t) x = w :=
      congrArg (fun q : {v : Basis n R // shapeOf v = clockShape t} => q.val)
        (e.apply_symm_apply ⟨w, hw⟩)
    have hbits : placeBits (clockShape t) x = placeBits (clockShape t) z ↔ x = z :=
      ⟨fun he => e.injective (Subtype.ext he), fun he => congrArg (placeBits (clockShape t)) he⟩
    rw [← hword]
    change geometryGamma hn C t z (legalWord hn (t, x)) =
      basisKet (placeBits (clockShape t) z) (placeBits (clockShape t) x)
    rw [gamma_coord_entry hn C (t, x) (t, z)]
    change (if t = t then C.prefixMatrix t.val x z else 0) = _
    simp [t, ArrangedCircuit.prefixMatrix, Matrix.one_apply, basisKet, hbits]
  · rw [geometry_gamma_sector hn C t z w hw]
    have hne : w ≠ placeBits (clockShape t) z := by
      intro h
      rw [h, shape_place_bits] at hw
      exact hw rfl
    simp [basisKet, hne]

/-- A positive gap counted with multiplicity implies a unique ground state up to phase. -/
private theorem unique_ground_of_gap {I : Type} [Fintype I] [DecidableEq I] (H : Hamiltonian I)
    (h2 : 2 ≤ Fintype.card I) (hgap : 0 < spectralGap H h2) : HasUniqueGroundState H := by
  classical
  let last : Fin (Fintype.card I) := ⟨Fintype.card I - 1, by omega⟩
  let j := (eigIdx I).symm last
  let v := eigVec H.mat H.herm j
  have hpos : 0 < Fintype.card I := by omega
  have hEnergy : H.herm.eigenvalues j = groundEnergy H hpos := by
    rw [eigenvalues_eq_eigenvalues₀, show eigIdx I j = last from (eigIdx I).apply_symm_apply last]
    rfl
  have hv : IsGroundVector H v := by
    refine ⟨normSq_eigVec _ _ _, fun u hu => ?_⟩
    rw [show rayleigh H.mat v = H.herm.eigenvalues j from rayleigh_eigVec _ _ _, hEnergy]
    exact groundEnergy_le_rayleigh H hpos u hu
  refine ⟨v, hv, fun u hu => ?_⟩
  let coeff (k : I) := (star (eigVec H.mat H.herm k)) ⬝ᵥ u
  have hOff (k : I) (hk : k ≠ j) : coeff k = 0 := by
    have hneq : eigIdx I k ≠ last := fun he => hk ((eigIdx I).injective (he.trans ((eigIdx I).apply_symm_apply last).symm))
    have hS := secondLowestEnergy_le_eigenvalues H h2 k hneq
    have hG : groundEnergy H hpos < secondLowestEnergy H h2 := sub_pos.mp hgap
    exact groundVector_coeffs_vanish H hpos u hu k (hG.trans_le hS)
  have hn : (∑ k, Complex.normSq (coeff k)) = 1 :=
    (parseval_eigVec H.mat H.herm u).trans hu.1
  refine ⟨coeff j, ?_, ?_⟩
  · rw [Finset.sum_eq_single j] at hn
    · exact hn
    · intro k _ hk
      rw [hOff k hk, Complex.normSq_zero]
    · simp
  · have he := eigVec_expansion H.mat H.herm u
    change u = ∑ k, coeff k • eigVec H.mat H.herm k at he
    rw [Finset.sum_eq_single j] at he
    · exact he
    · intro k _ hk
      rw [hOff k hk, zero_smul]
    · simp

/-- Every Hamiltonian on the corrected printed path, in particular both endpoints, has a simple ground state. -/
theorem geometry_printed_unique {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (p s : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    HasUniqueGroundState (geometryPath h C (geometryPrintedPenalty (clockLength n R) p) s) := by
  obtain ⟨h2, hg⟩ := geometry_printed_gap h hL C p s hp hp' hs hs'
  have hLpos : 0 < (clockLength n R : ℝ) := by
    exact_mod_cast (show 0 < clockLength n R by omega)
  exact unique_ground_of_gap _ h2 ((by positivity : 0 < 1 / (12 * (clockLength n R : ℝ) ^ 2)).trans_le hg)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
