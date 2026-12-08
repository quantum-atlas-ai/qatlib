/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometrySitePartition
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardTransfer
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryReturnTransfer

@[expose] public section

/-!
# Full-space norms of the geometrical transfers

The physical propagation matrices of [AharonovEtAl2007Adiabatic],
§4.4.2, act between definite local phases. Their norms follow
from the exact full-space matrix entries, including illegal words.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding.Encoding (matrix_one_norm_le)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The actual one-site transfer is the exact local block with an identity on spectators. -/
theorem top_transfer_norm {n R : ℕ} (a : Site n R) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖DownwardStep.topTransfer a U‖ ≤ ‖U‖ := by
  classical
  let f := phaseEmbedding .second (Or.inr rfl)
  let g := phaseEmbedding .first (Or.inl rfl)
  have hf (b : Fin 2) : Particle.bit (f b) = b := phase_embedding_bit _ _ b
  have hg (b : Fin 2) : Particle.bit (g b) = b := phase_embedding_bit _ _ b
  have he : DownwardStep.topTransfer a U =
      partitionLift (singleSitePartition a) (coordinateBlock f g (-U)) := by
    ext x y
    rw [local_lift_entry, coordinate_block_entry f g Particle.bit Particle.bit hf hg]
    change (if (x a).phase = .second ∧ (y a).phase = .first ∧
        (∀ p : Site n R, p ≠ a → x p = y p) then -U (x a).bit (y a).bit else 0) =
      if (singleSitePartition a x).2 = (singleSitePartition a y).2 then
        (if Particle.withBit .second (x a).bit = x a ∧ Particle.withBit .first (y a).bit = y a then
          (-U) (x a).bit (y a).bit else 0)
      else 0
    simp only [single_spectator_iff, phase_reencode_iff, Matrix.neg_apply, ← ite_and]
    exact ite_congr (propext (by tauto)) (fun _ => rfl) (fun _ => rfl)
  rw [he]
  exact (local_lift_norm_le _ _).trans ((coordinate_block_norm f g (-U)).trans_eq (norm_neg U))

/-- The actual two-site downward transfer acts between its indicated two phase pairs. -/
theorem pair_transfer_norm {n R : ℕ} (a b : Site n R) (hab : a ≠ b)
    (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖InteriorDownward.pairTransfer a b U‖ ≤ ‖U‖ := by
  classical
  let p := phaseEmbedding .second (Or.inr rfl)
  let q := phaseEmbedding .first (Or.inl rfl)
  let f := p.prodMap p
  let g := p.prodMap q
  let d : Particle × Particle → Fin 2 × Fin 2 := fun v => (v.1.bit, v.2.bit)
  have hf (i : Fin 2 × Fin 2) : d (f i) = i :=
    Prod.ext (phase_embedding_bit _ _ i.1) (phase_embedding_bit _ _ i.2)
  have hg (i : Fin 2 × Fin 2) : d (g i) = i :=
    Prod.ext (phase_embedding_bit _ _ i.1) (phase_embedding_bit _ _ i.2)
  have he : InteriorDownward.pairTransfer a b U =
      partitionLift (pairSitePartition a b hab) (coordinateBlock f g (-U)) := by
    ext x y
    rw [local_lift_entry, coordinate_block_entry f g d d hf hg]
    change (if (x a).phase = .second ∧ (y a).phase = .second ∧
        (x b).phase = .second ∧ (y b).phase = .first ∧
        (∀ p : Site n R, p ≠ a → p ≠ b → x p = y p) then
        -U ((x a).bit, (x b).bit) ((y a).bit, (y b).bit) else 0) =
      if (pairSitePartition a b hab x).2 = (pairSitePartition a b hab y).2 then
        (if (Particle.withBit .second (x a).bit, Particle.withBit .second (x b).bit) = (x a, x b) ∧
            (Particle.withBit .second (y a).bit, Particle.withBit .first (y b).bit) = (y a, y b) then
          (-U) ((x a).bit, (x b).bit) ((y a).bit, (y b).bit) else 0)
      else 0
    simp only [pair_spectator_iff, Prod.mk.injEq, phase_reencode_iff, Matrix.neg_apply, ← ite_and]
    exact ite_congr (propext (by tauto)) (fun _ => rfl) (fun _ => rfl)
  rw [he]
  exact (local_lift_norm_le _ _).trans ((coordinate_block_norm f g (-U)).trans_eq (norm_neg U))

/-- A dead-phase particle is exactly the single dead basis label. -/
private theorem dead_reencode (p : Particle) : Particle.dead = p ↔ p.phase = .dead := by
  cases p <;> decide

/-- An unborn-phase particle is exactly the single unborn basis label. -/
private theorem unborn_reencode (p : Particle) : Particle.unborn = p ↔ p.phase = .unborn := by
  cases p <;> decide

/-- The physical horizontal return transfers the bit identically between its two phase subspaces. -/
theorem return_transfer_norm {n R : ℕ} (s : ReturnStep n R) : ‖s.forwardTransfer‖ ≤ 1 := by
  classical
  let p := phaseEmbedding .second (Or.inr rfl)
  let q := phaseEmbedding .first (Or.inl rfl)
  let f : Fin 2 ↪ Particle × Particle :=
    ⟨fun v => (.dead, q v), fun _ _ h => q.injective (congrArg Prod.snd h)⟩
  let g : Fin 2 ↪ Particle × Particle :=
    ⟨fun v => (p v, .unborn), fun _ _ h => p.injective (congrArg Prod.fst h)⟩
  let df : Particle × Particle → Fin 2 := fun v => v.2.bit
  let dg : Particle × Particle → Fin 2 := fun v => v.1.bit
  have hf (v : Fin 2) : df (f v) = v := phase_embedding_bit _ _ v
  have hg (v : Fin 2) : dg (g v) = v := phase_embedding_bit _ _ v
  have hab : s.fromSite ≠ s.toSite := by
    intro h
    have hc := congrArg (fun a : Site n R => a.2.val) h
    change s.round.val = s.round.val + 1 at hc
    omega
  have he : s.forwardTransfer =
      partitionLift (pairSitePartition s.fromSite s.toSite hab)
        (coordinateBlock f g (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext x y
    rw [local_lift_entry, coordinate_block_entry f g df dg hf hg]
    change (if s.TransferMatch x y then (1 : ℂ) else 0) =
      if (pairSitePartition s.fromSite s.toSite hab x).2 = (pairSitePartition s.fromSite s.toSite hab y).2 then
        (if (Particle.dead, Particle.withBit .first (x s.toSite).bit) = (x s.fromSite, x s.toSite) ∧
            (Particle.withBit .second (y s.fromSite).bit, Particle.unborn) = (y s.fromSite, y s.toSite) then
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (x s.toSite).bit (y s.fromSite).bit else 0)
      else 0
    have hm : s.TransferMatch x y ↔
        (∀ a : Site n R, a ≠ s.fromSite → a ≠ s.toSite → x a = y a) ∧
        (y s.fromSite).phase = .second ∧ (y s.toSite).phase = .unborn ∧
        (x s.fromSite).phase = .dead ∧ (x s.toSite).phase = .first ∧
        (x s.toSite).bit = (y s.fromSite).bit := by
      exact ⟨fun h => ⟨h.spectator, h.fromSource, h.toSource, h.fromTarget, h.toTarget, h.bit⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
    simp only [pair_spectator_iff, Prod.mk.injEq, phase_reencode_iff, dead_reencode, unborn_reencode,
      Matrix.one_apply, ← ite_and]
    exact ite_congr (propext (hm.trans (by tauto))) (fun _ => rfl) (fun _ => rfl)
  rw [he]
  exact (local_lift_norm_le _ _).trans ((coordinate_block_norm f g _).trans matrix_one_norm_le)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
