/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SqEstimation.AliasPreprocess.IndexedCatalog

/-!
# Indexed alias preprocessing consumer

Three weighted entries represent two coordinates of a four-dimensional complex vector.
The checks exercise alias redirection, aggregation of repeated labels, zero mass off the
catalog, Euclidean normalization, and a workload that pays for setup.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.IndexedAliasCatalogRegression

open Qatlib.Concepts.SqEstimation.AliasPreprocess
open Qatlib.Concepts.SqEstimation.AliasPreprocess
open scoped BigOperators

/-- The compact catalog lists ambient coordinate two twice and omits coordinates one and three. -/
private def labels : WordArray 3 (Fin 4) := ⟨#[2, 0, 2], rfl⟩

/-- The catalog assigns weight four to coordinate two and weight one to coordinate zero. -/
private def weights : WordArray 3 ℕ := ⟨#[1, 1, 3], rfl⟩

/-- Aggregate the three compact entries into weights on the four ambient coordinates. -/
private theorem catalog_weights :
    ∀ k : Fin 4, catalogWeight labels weights k = (![1, 0, 4, 0] : Fin 4 → ℕ) k := by
  decide

/-- Three allocated RAM tables with empty pending stacks. -/
private def scratch : AliasRAM 3 :=
  ⟨wordArray (fun _ => 0), wordArray (fun _ => 0), wordArray id,
    [], [], 0, none, none, 0, 0, 0, 0, false⟩

/-- The positive total permits a nonempty uniform bucket-threshold input space. -/
private theorem total_eq : aliasWeightTotal (wordRead weights) = 5 := by
  simp [aliasWeightTotal, Fin.sum_univ_three, wordRead, weights]

/-- The supplied catalog has positive total weight. -/
private theorem total_pos : 0 < aliasWeightTotal (wordRead weights) := by
  rw [total_eq]
  decide

/-- A single compact bucket supplies both its direct label and the redirected label. -/
private theorem draws_distinguish_direct_and_alias :
    indexedSamples labels (ramPreprocess weights scratch)
      ([(1, 0), (1, 4)] : List (Fin 3 × Fin 5)) = [some 0, some 2] := by
  rw [indexed_samples_eq]
  decide

/-- The exact indexed law merges both entries for coordinate two and excludes coordinate one. -/
private theorem merges_repeated_labels :
    (indexedDrawLaw labels (ramPreprocess weights scratch) (by decide : 0 < 3) total_pos).prob 2 =
      (4 / 5 : ℝ) ∧
    (indexedDrawLaw labels (ramPreprocess weights scratch) (by decide : 0 < 3) total_pos).prob 1 =
      0 := by
  constructor <;> rw [indexed_draw_law_preprocessed, total_eq, catalog_weights] <;> norm_num

/-- A four-dimensional vector with real and non-real nonzero coordinates. -/
private noncomputable def signal : EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![1, 0, 2 * Complex.I, 0]

/-- Natural weights in the supplied catalog are exactly the coordinate squares of the signal. -/
private theorem signal_weights (k : Fin 4) :
    (catalogWeight labels weights k : ℝ) = 1 * ‖signal k‖ ^ 2 := by
  rw [catalog_weights]
  fin_cases k <;> norm_num [signal, norm_mul]

/-- The complex signal is sampled with its genuine Euclidean norm as the normalizer. -/
private theorem signal_probability :
    (indexedDrawLaw labels (ramPreprocess weights scratch) (by decide : 0 < 3) total_pos).prob 2 =
      ‖signal 2‖ ^ 2 / ‖signal‖ ^ 2 :=
  indexed_draw_law_length_square labels weights scratch total_pos signal 1 one_pos signal_weights 2

/-- Eight draws and twenty further SQ instructions suffice to amortize the actual setup. -/
private theorem workload_amortizes :
    let pairs := List.replicate 8
      ((0, ⟨0, total_pos⟩) : Fin 3 × Fin (aliasWeightTotal (wordRead weights)))
    catalogSetupInstructions weights scratch +
      indexedSqInstructions (ramPreprocess weights scratch) pairs 20 ≤
        2 * indexedSqInstructions (ramPreprocess weights scratch) pairs 20 := by
  dsimp only
  apply catalog_sq_instructions_le_twice
  simp

/-- One draw without further SQ work falls short of the actual setup instruction count. -/
private theorem single_draw_does_not_amortize :
    let pairs : List (Fin 3 × Fin (aliasWeightTotal (wordRead weights))) := [(0, ⟨0, total_pos⟩)]
    ¬ (1 + 1) * catalogSetupInstructions weights scratch ≤
      catalogSetupInstructions weights scratch +
        indexedSqInstructions (ramPreprocess weights scratch) pairs 0 := by
  dsimp only
  rw [catalog_setup_share_iff]
  simp only [Nat.one_mul, List.length_cons, List.length_nil]
  have h := initFullCode_length 3
  unfold catalogSetupInstructions
  omega

end QatlibTests.IndexedAliasCatalogRegression
