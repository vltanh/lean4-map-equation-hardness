module

public meta import Lean.Elab.Command
import all MapEquation
import all MapEquation.Analytic
import all MapEquation.Approximation
import all MapEquation.Calibration
import all MapEquation.Candidates
import all MapEquation.Codebooks
import all MapEquation.Collision
import all MapEquation.Comparison
import all MapEquation.Cube
import all MapEquation.CubeProfile
import all MapEquation.Cubic
import all MapEquation.Cycles
import all MapEquation.Defs
import all MapEquation.Depth
import all MapEquation.DoubleCover
import all MapEquation.EntropyBounds
import all MapEquation.FlatEmbedding
import all MapEquation.GapTransfer
import all MapEquation.Greedy
import all MapEquation.Grid
import all MapEquation.Hardness
import all MapEquation.HierarchicalGap
import all MapEquation.Hierarchy
import all MapEquation.MassCuts
import all MapEquation.MeanDepth
import all MapEquation.MetricRounding
import all MapEquation.Mixing
import all MapEquation.Objective
import all MapEquation.Peeling
import all MapEquation.Ports
import all MapEquation.Profiles
import all MapEquation.Reduction
import all MapEquation.Refinement
import all MapEquation.Regular
import all MapEquation.Relative
import all MapEquation.Rounding
import all MapEquation.Rows
import all MapEquation.Scales
import all MapEquation.Separation
import all MapEquation.Subdivision
import all MapEquation.Synthesis
import all MapEquation.TailEntropy
import all MapEquation.Tests
import all MapEquation.Transport
import all MapEquation.Trial
import all MapEquation.Walk
import all MapEquation.WalkProgress
import all MapEquation.WalkScale
import all MapEquation.WalkSeed
import all MapEquation.WalkSweep
import all Palomar.Solution

/-! Check every declaration belonging to a proof module, including private helpers. -/
open Lean Elab Command

namespace Audit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def targets : List Name :=
  [``MapEquation.Hier.entropyIdentity,
   ``MapEquation.Hier.entropyFloor,
   ``MapEquation.Hier.meanDepthBound,
   ``MapEquation.Hier.gridBounds,
   ``MapEquation.Hier.gridTest,
   ``MapEquation.Hier.liftTest,
   ``MapEquation.Walk.sweepCut,
   ``MapEquation.Refinement.pureCode,
   ``MapEquation.Refinement.walkCertificate,
   ``MapEquation.blockGap,
   ``MapEquation.blockTest]

elab "#audit" : command => do
  let env ← getEnv
  let mut seen : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MapEquation).isPrefixOf name || name == `Palomar.Solution then
      for c in data.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all permitted.contains do
          throwError m!"{c} depends on {axs}"
        if targets.contains c then
          logInfo m!"{c} depends on {axs}"
          seen := seen.insert c
  for c in targets do
    unless seen.contains c do throwError m!"Missing proof declaration {c}"

end Audit

#audit
