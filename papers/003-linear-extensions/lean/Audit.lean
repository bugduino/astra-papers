import Addresses
import Agreement
import Alignment
import Allocation
import BinaryMembership
import BinaryReduction
import Bounded
import CheckCode
import Comparison
import Compiler
import Completeness
import DeleteVertex
import Dense
import Density
import Deterministic
import Domain
import Emission
import EmitBits
import EmitBound
import EmitTest
import Emitter
import EndToEnd
import Endpoints
import Execute
import Families
import FeedControl
import FeedInput
import FeedRead
import FeedRun
import FeedSweep
import FeedTape
import Gadget
import GateCells
import GateClock
import GateFragments
import GateInitial
import GateLayer
import GateNames
import GatePrograms
import GateRegisters
import GateRemap
import GateRows
import GateSeries
import GateStep
import GateTree
import Gates
import Graph
import GraphBits
import GraphDegrees
import GraphLayout
import GraphOrder
import GraphShape
import GraphSigns
import Grid
import InputRows
import Integration
import IsolatedRanks
import Languages
import LayoutAddresses
import LayoutBatch
import LayoutBits
import LayoutChains
import LayoutChunks
import LayoutCompress
import LayoutEmit
import LayoutExpand
import LayoutIndex
import LayoutMatrix
import LayoutNamed
import LayoutNormalize
import LayoutNumber
import LayoutOccurrences
import LayoutOffset
import LayoutPlan
import LayoutPrefix
import LayoutProgram
import LayoutRef
import LayoutRows
import LayoutScan
import LayoutSlots
import LayoutTemplates
import LayoutTicket
import LayoutTokens
import Levels
import Link
import LinkAssembly
import LinkWeights
import Majority
import MatrixOutput
import MatrixTest
import Membership
import Normalize
import Occupancy
import Orbits
import Orders
import OutputTrack
import PairLayout
import PairOrder
import PairTransfer
import Program
import Programs
import Raw
import RawThreshold
import ReaderPlan
import ReaderPrefix
import ReaderSquare
import Readout
import Recognize
import Reduction
import RegisterBox
import RegisterCase
import RegisterCode
import RegisterFrame
import RegisterHalt
import RegisterLoops
import RegisterScan
import RegisterVerifier
import Representation
import Rounds
import SourceWork
import StackArith
import StackAtoms
import StackForms
import StackLink
import StackOps
import StackSyntax
import StackVerifier
import StackWires
import Stream
import StreamWork
import Study003Checks
import SubsetCounts
import SubsetOrder
import SweepBinary
import SweepLayout
import SweepRule
import SweepStack
import SweepTape
import Tape
import TapeBlocks
import TapeSimulation
import Transfers
import Uniform
import UniformWork
import Unroll
import Witness
import Work
import Lean.Util.CollectAxioms

/-!
Check the dependency closure of every theorem in the listed study modules.
Fail the build for an admission, an extra axiom or a missing module.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`Addresses, `Agreement, `Alignment, `Allocation, `BinaryMembership, `BinaryReduction, `Bounded, `CheckCode, `Comparison, `Compiler, `Completeness, `DeleteVertex, `Dense, `Density, `Deterministic, `Domain, `Emission, `EmitBits, `EmitBound, `EmitTest, `Emitter, `EndToEnd, `Endpoints, `Execute, `Families, `FeedControl, `FeedInput, `FeedRead, `FeedRun, `FeedSweep, `FeedTape, `Gadget, `GateCells, `GateClock, `GateFragments, `GateInitial, `GateLayer, `GateNames, `GatePrograms, `GateRegisters, `GateRemap, `GateRows, `GateSeries, `GateStep, `GateTree, `Gates, `Graph, `GraphBits, `GraphDegrees, `GraphLayout, `GraphOrder, `GraphShape, `GraphSigns, `Grid, `InputRows, `Integration, `IsolatedRanks, `Languages, `LayoutAddresses, `LayoutBatch, `LayoutBits, `LayoutChains, `LayoutChunks, `LayoutCompress, `LayoutEmit, `LayoutExpand, `LayoutIndex, `LayoutMatrix, `LayoutNamed, `LayoutNormalize, `LayoutNumber, `LayoutOccurrences, `LayoutOffset, `LayoutPlan, `LayoutPrefix, `LayoutProgram, `LayoutRef, `LayoutRows, `LayoutScan, `LayoutSlots, `LayoutTemplates, `LayoutTicket, `LayoutTokens, `Levels, `Link, `LinkAssembly, `LinkWeights, `Majority, `MatrixOutput, `MatrixTest, `Membership, `Normalize, `Occupancy, `Orbits, `Orders, `OutputTrack, `PairLayout, `PairOrder, `PairTransfer, `Program, `Programs, `Raw, `RawThreshold, `ReaderPlan, `ReaderPrefix, `ReaderSquare, `Readout, `Recognize, `Reduction, `RegisterBox, `RegisterCase, `RegisterCode, `RegisterFrame, `RegisterHalt, `RegisterLoops, `RegisterScan, `RegisterVerifier, `Representation, `Rounds, `SourceWork, `StackArith, `StackAtoms, `StackForms, `StackLink, `StackOps, `StackSyntax, `StackVerifier, `StackWires, `Stream, `StreamWork, `Study003Checks, `SubsetCounts, `SubsetOrder, `SweepBinary, `SweepLayout, `SweepRule, `SweepStack, `SweepTape, `Tape, `TapeBlocks, `TapeSimulation, `Transfers, `Uniform, `UniformWork, `Unroll, `Witness, `Work]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Lean.CollectAxioms.State := {}
  let mut total := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing study module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if let .axiomInfo _ := c then
        -- The compiler produces internal unsafe runtime stubs. A theorem
        -- depending on any such stub still fails the check below.
        unless c.isUnsafe && c.name.isInternal do
          throwError "Local axiom {c.name}"
      if c.isTheorem then
        checked := (((Lean.CollectAxioms.collect c.name).run env).run checked).2
        for a in checked.axioms do
          unless allowed.contains a do
            throwError "{c.name} depends on {a}"
        total := total + 1
  logInfo m!"Checked axiom dependencies of {total} theorem declarations in {modules.length} modules."
