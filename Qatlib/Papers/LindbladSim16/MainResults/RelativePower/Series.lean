/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Compiled

@[expose] public section

/-!
# Independent oracle work registers on one common system
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Relative

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

variable {Q : Device Ω}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit (Gate)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (appendData appendData_pair prefixBits prefix_place suffix suffix_place many many_cons space)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding

variable {D m : ℕ}

namespace Compiled

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {e : I ↪ Reg b} {f : J ↪ Reg c} {d : Fin D ↪ Reg n}
  {U : Ω → Gate I D} {V : Ω → Gate J D}

/-- Fresh ancillary registers with a single shared system.
Both lists use the same unknown device. -/
theorem fresh (hu : Compiled Q (fun _ => pair e d) U g)
    (hv : Compiled Q (fun _ => pair f d) V h) :
    Compiled Q (fun _ => pair (pair e f) d) (fun ω => Circuit.fresh (U ω) (V ω)) (g+h) := by
  let p := (Equiv.prodAssoc I J (Fin D)).symm
  let q := Circuit.second I J D
  let E := fun _ : Ω => pair (pair e f) d
  have hh : Compiled Q E
      (fun ω => Matrix.reindex p p ((1 : Matrix I I ℂ) ⊗ₖ V ω)) h := by
    refine hv.lift p (fun _ x => appendData (suffix c (e x)) n)
      (fun _ _ => (suffix_place _ _).append _) ?_ ?_
    · rintro _ i ⟨j,k⟩
      exact (appendData_pair (e:=f) (d:=d) (suffix c (e i)) j k).symm
    · intro ω x y
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  have hg : Compiled Q E
      (fun ω => Matrix.reindex q q ((1 : Matrix J J ℂ) ⊗ₖ U ω)) g := by
    refine hu.lift q (fun _ y => appendData (prefixBits b (f y)) n)
      (fun _ _ => (prefix_place _ _).append _) ?_ ?_
    · rintro _ j ⟨i,k⟩
      exact (appendData_pair (e:=e) (d:=d) (prefixBits b (f j)) i k).symm
    · intro ω x y
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rw [add_comm g h]
  exact hh.mul hg

/-- Each copy has its own work register and its own charged
query calls. The physical system is shared by all copies. -/
theorem series (hu : Compiled Q (fun _ => pair e d) U g) (r : ℕ) :
    Compiled Q (fun _ => pair (many e r) d) (fun ω => Circuit.series (U ω) r) (r*g) := by
  induction r with
  | zero =>
    simp only [Circuit.series,zero_mul]
    exact idle _ _
  | succ r ih =>
    rw [Nat.succ_mul,add_comm (r*g)]
    refine (hu.fresh ih).rename (fun _ => Circuit.pack I D r) ?_ ?_
    · rintro _ ⟨⟨x,y⟩,z⟩
      change (regAppendEquiv _ n).symm (many e (r+1) (Fin.cons x y),d z) =
        (regAppendEquiv _ n).symm (pair e (many e r) (x,y),d z)
      rw [many_cons]
      rfl
    · intro ω x y
      simp only [Circuit.series,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

end Compiled

end Qatlib.Papers.LindbladSim16.MainResults.Relative
