import Monotone
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := (
    "AvoidVertices Circuit CliqueLift CliqueLimit CliqueMain Columns Dag DepthArithmetic " ++
    "DepthBridge DepthBudget DepthCascade DepthCut DepthFirst DepthFlow DepthFrame DepthFromFrame" ++
    " DepthGroups DepthLast DepthLevels DepthMasks DepthMax DepthPick DepthPlan DepthPosterior " ++
    "DepthProtocol DepthRates DepthRestore DepthReverse DepthRoute DepthSample DepthSeed " ++
    "DepthSimulation DepthSplit DepthStart DepthSwitch DepthSwitchSharp DepthTags DepthThin " ++
    "DepthTransport DirectAsymptotic DirectBound DirectColors DirectCompile DirectCompress " ++
    "DirectDAG DirectDelete DirectGraphs DirectLoss DirectMain DirectMinimum DirectPartition " ++
    "DirectProfile DirectSharp DirectUpper EdgeKernel EdgeStep Exclusion FragAdaptive " ++
    "FragAdaptiveUniform FragAgreements FragAlign FragAlphabet FragAvoid FragBasic FragBranch " ++
    "FragBranchCost FragConditional FragConvolve FragCopies FragCore FragCoreFinite FragCoreMix " ++
    "FragCorePiece FragCoreScale FragDelete FragEnergy FragEvent FragFixed FragFlow FragGroup " ++
    "FragHolder FragIterate FragLetterBlocks FragLetters FragLight FragLocal FragMask " ++
    "FragMaskPost FragMatching FragMix FragMixed FragMixedBill FragMixedColor FragMixedCost " ++
    "FragMixedDecode FragMixedMin FragMoving FragPost FragPosterior FragProjection FragProtect " ++
    "FragQuery FragRegions FragRepair FragRestore FragRetained FragReveal FragRound FragRows " ++
    "FragShatter FragShrink FragShrinkMask FragSmall FragSpread FragStudy FragTags FragTests " ++
    "FragThin FragThinCost FragThresholds FragTrials FragTune FragVariation FragWeak " ++
    "FragWeakBridge GraphCount IndexBudget IndexColumns IndexDepth IndexFrame IndexGame " ++
    "IndexJoint IndexLimit IndexPick IndexScale IndexStep IndexTransport ListSample Lists " ++
    "MaskCost MaskEnd MaskFrames MaskLayer MaskLoss MaskPlan MaskPostCost MaskScale MatchBudgets " ++
    "MatchGame MatchScale MatchSupply Matching MatchingLimit MatchingMain MatchingPromise " ++
    "MeetColumns PermSpread Proposals Rectangle RowDag RowExact RowMatch ScaleLimit " ++
    "SelectResidual SimplePromise SparseAlphabet SparseAvoid SparseBadBlocks SparseBlock " ++
    "SparseBudget SparseChannel SparseCode SparseCore SparseCount SparseCoupling SparseDual " ++
    "SparseEventually SparseExponential SparseFourier SparseGap SparseHalf SparseIndex " ++
    "SparseIndexCost SparseIndexMass SparseIndexState SparseIndexStop SparseIteration " ++
    "SparseIterationStep SparseLaw SparseLower SparseMain SparseMoment SparseMomentBase " ++
    "SparseMomentScore SparseMomentSplit SparseOptimum SparsePack SparsePartition SparsePlan " ++
    "SparsePrefix SparsePrice SparseRare SparseRatio SparseRectangle SparseRep SparseRepBase " ++
    "SparseResults SparseSample SparseScale SparseSelect SparseShare SparseSharingCost " ++
    "SparseSharp SparseShatter SparseSplice SparseStep SparseSubcube SparseSupply SparseThin " ++
    "SparseThinning SparseTilt SparseTune SparseUpper Triangle UnionCap Width Monotone").splitOn " "
  let mut found : CollectAxioms.State := {}
  let mut count := 0
  for s in names do
    let some i := env.getModuleIdx? s.toName | throwError "Not imported: {s}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
      found := ((CollectAxioms.collect ci.name).run env).run found |>.2
      count := count + 1
  let allowed := #[`Classical.choice, `Quot.sound, `propext]
  for a in found.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  IO.println s!"Checked {count} safe declarations across {names.length} local modules."
  IO.println s!"Axioms used: {found.axioms.qsort Name.lt}"

#print axioms Comparison.Direct.clique_limit
#print axioms Comparison.Direct.clique_ratio
#print axioms Comparison.Direct.direct_lower_bound
#print axioms Comparison.Direct.sharper_bound
#print axioms Comparison.Direct.bipartite_asymptotic
#print axioms Frag.spread_frag
#print axioms Sparse.sharp
#print axioms Frag.Mixture.core_mixture
#print axioms Frag.Letters.alphabet_upper
#print axioms Frag.Letters.alphabet_lower
#print axioms Sparse.sharp_shattering
#print axioms Sparse.Index.polynomial_widths
#print axioms Comparison.Depth.binary_depth
#print axioms Frag.weak_uniform
#print axioms Frag.fixed_post
#print axioms Frag.two_tags_full
#print axioms Frag.maskspread_exp
#print axioms Frag.adaptive_uniform
#print axioms Comparison.Depth.Schedule.gain
#print axioms Comparison.Lifting.frames
#print axioms Comparison.triangle_index
#print axioms Comparison.Depth.sharp_switch
#print axioms Frag.ordered_tags_full
#print axioms Comparison.Lifting.dag_rows
#print axioms Comparison.index_lifting
#print axioms Comparison.Direct.clique_leading
#print axioms Comparison.Lists.short_lists
#print axioms Comparison.Matching.matching
#print axioms Comparison.Matching.gap
#print axioms Comparison.Matching.matching_gap
#print axioms Frag.Mixed.threshold
#print axioms Comparison.Edges.edge_couple
#print axioms Comparison.Lifting.matching_rows
