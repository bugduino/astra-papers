import ReductionTime
import BitOrder
import PaperCosts
import BitTests
import CompletePins
import LiteralPlan
import JointWriter
import TableTest
import TableSampler
import LocalCheck
import LineProgram
import SelectedSeeds
import FullWalk
import Lean

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000
#print PriceTime.Binary.Meter.Sample
#print PriceTime.Binary.Meter.Decide
#print PriceTime.Binary.Recognizes
#check PriceTime.Binary.Meter.expand
#check PriceTime.Binary.Meter.sampler
#check PriceTime.Binary.Meter.test
#check PriceTime.Binary.Meter.uniqueSample
#check PriceTime.Binary.Meter.uniqueTest
#check PriceTime.Binary.flagReader
#check PriceTime.Binary.localReader
#check PriceTime.Binary.tableReader
#check PriceTime.Binary.inputOrder
#check PriceTime.Binary.inputAll
#check PriceTime.Binary.exponent
#print PriceTime.Extension.Instance
#print PriceTime.Extension.Runs
#print PriceTime.Extension.completes
#check PriceTime.Extension.formulaUnique
#check PriceTime.Extension.inputFits
#check PriceTime.Extension.reduceSAT
#check PriceTime.Extension.construct
#check PriceTime.Extension.correct
#print PriceTime.Binary.Produces
#check PriceTime.Binary.singleTape
#check PriceTime.Binary.singleTest
#check PriceTime.Binary.tableUnary
#check PriceTime.Binary.localUnary
#check PriceTime.Binary.satUnary
#check PriceTime.Binary.simulate
#check PriceTime.Binary.operate_ok
#check PriceTime.Binary.operate_cost
#check PriceTime.Binary.fairTape
#check PriceTime.Binary.stream_ok
#print PriceTime.Binary.Generates
#check PriceTime.Binary.localBits
#check PriceTime.Binary.tableBits
#check PriceTime.Binary.satBits
#print PriceTime.Binary.Decides
#check PriceTime.Binary.tableTestBits
#check PriceTime.Binary.flagBits
#check PriceTime.Binary.localTestBits
#check PriceTime.literalCost
#check PriceTime.prefixCost
#check PriceTime.satLaw
#check PriceTime.tableLaw
#check PriceTime.wholeTable
#check PriceTime.Table.matrix
#check PriceTime.Table.report
#check PriceTime.flagMember
#check PriceTime.tableMember
#print PriceTime.PrefixCost
#check PriceTime.SatDim.matrix
#check PriceTime.conditionalSatLaw
#print PriceTime.LiteralCost
#check PriceTime.Pins.identical
#check PriceTime.prefixFromLiterals
#check PriceTime.satFromLiterals
#check PriceTime.localLaw
#check PriceTime.wholeLocal
#check PriceTime.localTest
#check PriceTime.lines
#check PriceTime.satKey
#check PriceTime.tableKey
#check PriceTime.tableTickets
#check PriceTime.satTickets
#check PriceTime.localTickets
#check PriceTime.eval
#check PriceTime.rotationTime
#check PriceTime.routes

run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (n, ci) =>
    if (`PriceTime).isPrefixOf n && ci.isTheorem then some n else none
  for n in [`PriceTime.Extension.formulaUnique,`PriceTime.Extension.inputFits,`PriceTime.Extension.reduceSAT,`PriceTime.Extension.construct,`PriceTime.Extension.correct,
      `PriceTime.Binary.inputOrder,`PriceTime.Binary.inputAll,`PriceTime.Binary.exponent,
      `PriceTime.Binary.Meter.expand,`PriceTime.Binary.Meter.sampler,`PriceTime.Binary.Meter.test,`PriceTime.Binary.Meter.uniqueSample,`PriceTime.Binary.Meter.uniqueTest,`PriceTime.Binary.flagReader,`PriceTime.Binary.localReader,`PriceTime.Binary.tableReader,
      `PriceTime.Binary.singleTape,`PriceTime.Binary.singleTest,`PriceTime.Binary.tableUnary,`PriceTime.Binary.localUnary,`PriceTime.Binary.satUnary,
      `PriceTime.Binary.simulate,`PriceTime.Binary.operate_ok,`PriceTime.Binary.operate_cost,`PriceTime.Binary.stream_ok,`PriceTime.Binary.localBits,`PriceTime.Binary.tableBits,`PriceTime.Binary.satBits,`PriceTime.Binary.tableTestBits,`PriceTime.Binary.flagBits,`PriceTime.Binary.localTestBits,`PriceTime.literalCost,`PriceTime.prefixCost,`PriceTime.satLaw,`PriceTime.Pins.identical,`PriceTime.prefixFromLiterals,`PriceTime.satFromLiterals,`PriceTime.SatDim.matrix,`PriceTime.conditionalSatLaw,`PriceTime.flagMember,`PriceTime.tableMember,`PriceTime.tableLaw,`PriceTime.wholeTable,`PriceTime.Table.matrix,`PriceTime.Table.report,`PriceTime.wholeLocal,`PriceTime.localLaw,`PriceTime.tableTickets,`PriceTime.satTickets,
      `PriceTime.localTickets,`PriceTime.towerTime,`PriceTime.lines,`PriceTime.eval,`PriceTime.tableKey,
      `PriceTime.rotationTime,`PriceTime.routes,`PriceTime.satKey,`PriceTime.satLengths,`PriceTime.localTest] do
    unless names.contains n do throwError "absent declaration {n}"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  IO.println s!"Checked {names.length} theorems in PriceTime, including generated theorems"
  IO.println s!"Axioms in their transitive closure {s.axioms}"
  for ax in s.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
