import Addressed
import Arithmetic
import Bank
import BinaryField
import BitClock
import BitField
import BitScan
import BitSearch
import BitTables
import Buffers
import Build
import CachePlan
import CachedRows
import ChoiceOrder
import ChoiceStream
import ColorClock
import ColorSweep
import Colors
import Compare
import Construction
import ControlVisits
import Cover
import Cuts
import DigitJobs
import DigitLevels
import DigitLiterals
import DigitReads
import DigitSchedule
import Direct
import Emit
import Extension
import Factory
import Fast
import FastBound
import FieldAllowance
import FieldList
import FirstHash
import GateCost
import GateLine
import GateNumber
import GateOutput
import GateStream
import Gates
import Generated
import Greedy
import Growth
import Handles
import HashAssembly
import HashOutput
import HashSchedule
import HashTree
import HazardFPT
import Heap
import HeapTime
import IndexPolynomial
import InitialSweep
import KeyClock
import KeyLevels
import KeyMeter
import KeyProgram
import KeyRows
import KeyScan
import LocalStream
import LookupTable
import Mask
import Menu
import MenuCalls
import MenuKeys
import MessageRows
import NameTable
import Naming
import Network
import OffsetCopy
import OffsetFlow
import OffsetOutput
import OffsetWork
import OrderCost
import OrderStream
import PaidOutput
import PaidSurvey
import PairArray
import PairAssembly
import PairBit
import PairBranch
import PairBucket
import PairChoices
import PairCompiler
import PairComposition
import PairCopy
import PairCurve
import PairDependent
import PairDimensions
import PairDistinct
import PairDivide
import PairEquality
import PairEvery
import PairField
import PairFlat
import PairGreedy
import PairHashes
import PairInk
import PairInstruction
import PairJoin
import PairKeys
import PairKit
import PairLevels
import PairLists
import PairLogic
import PairLoop
import PairMachine
import PairMasks
import PairMemo
import PairMenu
import PairModulus
import PairMonomial
import PairName
import PairNodes
import PairNumbers
import PairPalette
import PairParity
import PairParts
import PairPicks
import PairPolynomial
import PairProduct
import PairProfiles
import PairReport
import PairRespond
import PairResult
import PairRow
import PairSaved
import PairScale
import PairSchedule
import PairSection
import PairSelect
import PairSend
import PairShrink
import PairSquare
import PairStage
import PairStartup
import PairStates
import PairToeplitz
import PairTrial
import PairUpdate
import PairVote
import PairWalk
import PairWords
import PairWriter
import PartStream
import Partition
import Pipeline
import ProfileStream
import Public
import Question
import RawProfiles
import ReadLevels
import ReadLiterals
import ReadOutput
import ReadStore
import Recolor
import Requests
import ResolverAction
import ResolverBits
import ResolverBound
import ResolverCost
import ResolverCurve
import ResolverField
import ResolverNames
import ResolverSum
import ResolverTests
import Result
import ScanAnswers
import ScanCompiler
import ScanKit
import ScanMenu
import ScanNames
import ScanOutput
import ScanRates
import ScanTests
import Schedule
import ScheduledOutput
import SeedFamily
import SeedRows
import SeedTree
import SourceClock
import SourceLevels
import SourceMeter
import SourcePass
import SourceProbe
import StackConstruction
import StackControl
import StackExecute
import StackFold
import StackHeap
import StackProgram
import StackTable
import StackTape
import StackWords
import StateStream
import StateWorking
import Steps
import Strong
import Synthesis
import TableWork
import Tables
import Tape
import TemplateReads
import Toeplitz
import Transcript
import TreeClock
import Uniform
import Visits
import Lean.Util.CollectAxioms

/-!
Check the dependency closure of every theorem in the listed study modules.
Fail the build for an admission, an extra axiom or a missing module.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [
    `Addressed, `Arithmetic, `Bank, `BinaryField, `BitClock,
    `BitField, `BitScan, `BitSearch, `BitTables, `Buffers,
    `Build, `CachePlan, `CachedRows, `ChoiceOrder, `ChoiceStream,
    `ColorClock, `ColorSweep, `Colors, `Compare, `Construction,
    `ControlVisits, `Cover, `Cuts, `DigitJobs, `DigitLevels,
    `DigitLiterals, `DigitReads, `DigitSchedule, `Direct, `Emit,
    `Extension, `Factory, `Fast, `FastBound, `FieldAllowance,
    `FieldList, `FirstHash, `GateCost, `GateLine, `GateNumber,
    `GateOutput, `GateStream, `Gates, `Generated, `Greedy,
    `Growth, `Handles, `HashAssembly, `HashOutput, `HashSchedule,
    `HashTree, `HazardFPT, `Heap, `HeapTime, `IndexPolynomial,
    `InitialSweep, `KeyClock, `KeyLevels, `KeyMeter, `KeyProgram,
    `KeyRows, `KeyScan, `LocalStream, `LookupTable, `Mask,
    `Menu, `MenuCalls, `MenuKeys, `MessageRows, `NameTable,
    `Naming, `Network, `OffsetCopy, `OffsetFlow, `OffsetOutput,
    `OffsetWork, `OrderCost, `OrderStream, `PaidOutput, `PaidSurvey,
    `PairArray, `PairAssembly, `PairBit, `PairBranch, `PairBucket,
    `PairChoices, `PairCompiler, `PairComposition, `PairCopy, `PairCurve,
    `PairDependent, `PairDimensions, `PairDistinct, `PairDivide, `PairEquality,
    `PairEvery, `PairField, `PairFlat, `PairGreedy, `PairHashes,
    `PairInk, `PairInstruction, `PairJoin, `PairKeys, `PairKit,
    `PairLevels, `PairLists, `PairLogic, `PairLoop, `PairMachine,
    `PairMasks, `PairMemo, `PairMenu, `PairModulus, `PairMonomial,
    `PairName, `PairNodes, `PairNumbers, `PairPalette, `PairParity,
    `PairParts, `PairPicks, `PairPolynomial, `PairProduct, `PairProfiles,
    `PairReport, `PairRespond, `PairResult, `PairRow, `PairSaved,
    `PairScale, `PairSchedule, `PairSection, `PairSelect, `PairSend,
    `PairShrink, `PairSquare, `PairStage, `PairStartup, `PairStates,
    `PairToeplitz, `PairTrial, `PairUpdate, `PairVote, `PairWalk,
    `PairWords, `PairWriter, `PartStream, `Partition, `Pipeline,
    `ProfileStream, `Public, `Question, `RawProfiles, `ReadLevels,
    `ReadLiterals, `ReadOutput, `ReadStore, `Recolor, `Requests,
    `ResolverAction, `ResolverBits, `ResolverBound, `ResolverCost, `ResolverCurve,
    `ResolverField, `ResolverNames, `ResolverSum, `ResolverTests, `Result,
    `ScanAnswers, `ScanCompiler, `ScanKit, `ScanMenu, `ScanNames,
    `ScanOutput, `ScanRates, `ScanTests, `Schedule, `ScheduledOutput,
    `SeedFamily, `SeedRows, `SeedTree, `SourceClock, `SourceLevels,
    `SourceMeter, `SourcePass, `SourceProbe, `StackConstruction, `StackControl,
    `StackExecute, `StackFold, `StackHeap, `StackProgram, `StackTable,
    `StackTape, `StackWords, `StateStream, `StateWorking, `Steps,
    `Strong, `Synthesis, `TableWork, `Tables, `Tape,
    `TemplateReads, `Toeplitz, `Transcript, `TreeClock, `Uniform,
    `Visits]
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
