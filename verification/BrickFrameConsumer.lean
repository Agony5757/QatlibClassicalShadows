module

import QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
import Mathlib.Tactic.NormNum

open scoped Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicOperator
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame

-- One physical two-qubit brick uses the periodic seam, including both repeated neighbors.
example : (firstLayer 0 * secondLayer 0).trace = 60 := by
  rw [periodic_operator_trace,
    QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer.transfer_trace]
  norm_num [Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
    Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]

-- Two bricks have distinct matchings. Closing the periodic seam gives
-- 4752, the four-wire value before division by the two local normalizations.
example : (firstLayer 1 * secondLayer 1).trace = 4752 := by
  rw [periodic_operator_trace,
    QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer.transfer_trace]
  norm_num [Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
    Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]

-- The one-brick measurement has diagonal frame coefficient one fifth.
example {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (ν : FinDist H) (U : G → Op) (V : H → Op)
    (hu : ∀ g, (U g)ᴴ * U g = 1) (hv : ∀ h, (V h)ᴴ * V h = 1)
    (du : SwapRange μ U) (dv : SwapRange ν V) (P W : Op)
    (p1 : P.trace = 1) (p2 : (P*P).trace = 1)
    (w0 : W.trace = 0) (w2 : (W*W).trace = 4) :
    frameDiagonal 0 μ ν U V (fun _ => P) (fun _ => W) = 1/5 := by
  rw [periodic_frame_diagonal 0 μ ν U V hu hv du dv _ _ (fun _ => p1)
    (fun _ => p2) (fun _ => w0) (fun _ => w2)]
  norm_num [periodicFactor, Qatlib.Papers.BrickShad23.TraceRecurrence.periodicTrace,
    Qatlib.Papers.BrickShad23.TraceRecurrence.periodicAux]
