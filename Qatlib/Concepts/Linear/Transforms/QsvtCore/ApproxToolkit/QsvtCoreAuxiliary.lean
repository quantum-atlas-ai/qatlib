/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.PhaseErrorBound.PhaseErrorSum.QsvtCore
public import Qatlib.Concepts.Information.Channels.KrausRepresentation.ChannelStructureContext
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.GslwSourceQsvt
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SketchSpectral.SvtGramTransferSamp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.LinearAlgebra.Lagrange
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureKraus
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Naimark.ChannelStructureMeasurement
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Naimark.ChannelStructureNaimark
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureStinespring
public import Qatlib.Concepts.Information.Channels.ChannelTheory.TwirlChannel

@[expose] public section

/-!
# Supporting imports for QSVT approximation

This module gathers the phase-error, QSVT existence, spectral-transfer, and channel-structure
interfaces used by the approximation toolkit. It prepares the `QsvtCore.ApproxToolkit`
namespaces and the operator-norm and integration settings used by downstream polynomial
constructions. Background and related constructions are discussed in [GilyenSuLowWiebe2019].

## References

* [Gilyén et al., 2019][GilyenSuLowWiebe2019]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Qatlib.Concepts.TrotterFormula.SuzukiFourth

namespace Qatlib.Concepts.QsvtCore.ApproxToolkit

open scoped BigOperators

end Qatlib.Concepts.QsvtCore.ApproxToolkit

namespace Qatlib.Concepts.QsvtCore.ApproxToolkit.S1_QSVT_CORE

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator Classical BigOperators

section Clause11Th20Materials

open Qatlib
open Qatlib.Concepts.QsvtCore.PhaseExistence.GslwSourceQsvt
open Qatlib.Concepts.QsvtCore.PhaseExistence.GslwSourceQsvt.GslwSourceQsvt

end Clause11Th20Materials

section Clause12Cor21Materials

open Module Qatlib.Concepts.QsvtCore.PhaseExistence.GslwSourceQsvt
open Qatlib.Concepts.QsvtCore.PhaseExistence.GslwSourceQsvt.GslwSourceQsvt
open Qatlib.Concepts.SpectralSketch.SketchSpectral
open Qatlib
open Qatlib

end Clause12Cor21Materials

section Clause14RectMaterials

set_option autoImplicit false

noncomputable section

open Polynomial Real

end

set_option autoImplicit false

noncomputable section

open Polynomial Real
open scoped BigOperators

end

set_option autoImplicit false

noncomputable section

open Polynomial Real
open scoped BigOperators

end

set_option autoImplicit false

noncomputable section

open Polynomial Real
open scoped BigOperators
open Qatlib

end

set_option autoImplicit false

noncomputable section

open Polynomial Real
open scoped BigOperators
open Qatlib
end

end Clause14RectMaterials

section Clause13SignMaterials

open Real intervalIntegral MeasureTheory Polynomial

end Clause13SignMaterials

end Qatlib.Concepts.QsvtCore.ApproxToolkit.S1_QSVT_CORE
