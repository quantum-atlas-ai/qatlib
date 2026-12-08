/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryGammaEdge
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardCompression
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnHistory

@[expose] public section

/-!
# The two propagation sweeps in the source gamma basis

For [AharonovEtAl2007Adiabatic], Claim 4.4, the actual upward
operators and the downward operators at the circuit's corrected
addresses have the same fixed-input clock edge in the gamma
basis. It suffices to use the arranged prefix update in the
downward sweep and prefix equality in the upward sweep.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A full-coordinate diagonal condition selects the same clock block as the data identity. -/
private theorem diagonal_time_entry {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a b : α × β) (t : α) :
    (if (a.1 = b.1 ∧ a.2 = b.2) ∧ a.1 = t then (1 : ℂ) else 0) =
      if a.1 = t ∧ b.1 = t then if a.2 = b.2 then 1 else 0 else 0 := by
  rw [← ite_and]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · rintro ⟨⟨ht, hx⟩, hr⟩
    exact ⟨⟨hr, ht.symm.trans hr⟩, hx⟩
  · rintro ⟨⟨ha, hb⟩, hx⟩
    exact ⟨⟨ha.trans hb.symm, hx⟩, ha⟩

/-- A signed entry is the negative of the corresponding clock block. -/
private theorem neg_block_entry (p : Prop) [Decidable p] (z : ℂ) :
    (if p then -z else 0) = -(if p then z else 0) := by
  by_cases h : p <;> simp [h]

/-- The conjugate signed entry reverses the clock block's condition and conjugates the data. -/
private theorem adjoint_neg_entry (p q : Prop) [Decidable p] [Decidable q] (z : ℂ) :
    star (if q ∧ p then -z else 0) = -(if p ∧ q then star z else 0) := by
  by_cases h : p ∧ q
  · rw [ite_eq_left h, ite_eq_left (and_comm.mp h), star_neg]
  · have hn : ¬ (q ∧ p) := fun h' => h (and_comm.mp h')
    rw [ite_eq_right h, ite_eq_right hn, star_zero, neg_zero]

namespace DownwardStep

/-- The compressed physical downward term has the actual logical gate in its forward block. -/
theorem product_gate_edge {n R : ℕ} (s : DownwardStep n R) (hn : 0 < n)
    (C : ArrangedCircuit n R) :
    (s.propagation C).mat.submatrix (legalWord hn) (legalWord hn) =
      gateEdge s.beforeTime s.afterTime (C.gateMatrixAt s.beforeTime.val) := by
  classical
  rw [show (s.propagation C).mat.submatrix (legalWord hn) (legalWord hn) =
    (fun a b => s.clockEntry C a b) from s.history_compression C]
  ext a b
  simp only [clockEntry, gateEdge, timeCorner, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [diagonal_time_entry, adjoint_neg_entry]
  simp only [neg_block_entry, sub_eq_add_neg]

/-- The corrected downward operator has the fixed input clock edge, also for nontrivial gates. -/
theorem gamma_compression {n R : ℕ} (s : DownwardStep n R) (hn : 0 < n)
    (C : ArrangedCircuit n R) :
    gammaCompression hn C (s.propagation C) = gateEdge s.beforeTime s.afterTime 1 := by
  unfold gammaCompression
  rw [s.product_gate_edge hn C]
  apply rotate_gate_edge
  rw [s.after_time_succ, ArrangedCircuit.prefixMatrix]

end DownwardStep

namespace ReturnStep

/-- The compressed physical return term has identity as its logical gate, including at both ends. -/
theorem product_gate_edge {n R : ℕ} (s : ReturnStep n R) (hn : 0 < n) :
    s.propagation.mat.submatrix (legalWord hn) (legalWord hn) =
      gateEdge s.beforeTime s.afterTime 1 := by
  classical
  have h := s.history_compression
  change s.propagation.mat.submatrix (legalWord hn) (legalWord hn) = _ at h
  rw [h]
  ext a b
  simp only [gateEdge, timeCorner, Matrix.add_apply, Matrix.sub_apply,
    Matrix.conjTranspose_one, Matrix.one_apply]
  simp only [diagonal_time_entry]
  have hr :
      (if (b.1 = s.afterTime ∧ a.1 = s.beforeTime) ∧ b.2 = a.2 then (1 : ℂ) else 0) =
        if (a.1 = s.beforeTime ∧ b.1 = s.afterTime) ∧ a.2 = b.2 then 1 else 0 :=
    ite_congr (propext (and_congr and_comm eq_comm)) (fun _ => rfl) (fun _ => rfl)
  rw [hr]
  simp only [ite_and]

/-- The actual return operator has the fixed input clock edge, also at the round and circuit ends. -/
theorem gamma_compression {n R : ℕ} (s : ReturnStep n R) (hn : 0 < n)
    (C : ArrangedCircuit n R) :
    gammaCompression hn C s.propagation = gateEdge s.beforeTime s.afterTime 1 := by
  unfold gammaCompression
  rw [s.product_gate_edge hn]
  apply rotate_gate_edge
  rw [s.prefix_eq C, Matrix.one_mul]

end ReturnStep
end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
