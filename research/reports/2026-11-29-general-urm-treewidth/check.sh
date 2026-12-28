#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake build MathProofs.URMTreewidth.Mandatory MathProofs.URMTreewidth.Counting)
olean_dir="$(mktemp -d)"
trap 'rm -rf "$olean_dir"' EXIT
(
  cd "$repo"
  lake env bash -c '
    set -euo pipefail
    export LEAN_PATH="$1:$LEAN_PATH"
    for file in URMRankRefinement URMSignedRank URMCohort URMBridgeVerifier \
        URMRankCertificate URMRankExistence URMKotzigTransfer URMThresholdCompression \
        URMForestLift URMRecompression URMReduction URMKruskal URMExterior URMVertexLift \
        URMTraceNames URMSlotLift URMStateKey URMPieceWitness URMInduced URMObstruction \
        URMAlignment URMFiniteKey URMParent URMProject URMDouble URMOptimumFilter URMUnrank \
        URMConditioned URMSigns URMFiber URMRows URMPins URMCells URMJoinCells URMRun \
        URMTransition URMGraphPaths URMGraphSafety URMSubtreeWitness URMEndpointOrders \
        URMRescale URMJoinForest URMOutput URMRowJoin URMTable URMCanonical URMRowForest \
        URMIntroduce URMClean URMSlots URMForget URMEdge URMNumbering \
        URMRunTransport URMTagRun URMInflateRun URMInflateJoin URMPartialNames \
        URMNumberedLift URMOriginalLift URMNumberedSafe \
        URMVisibleMerge URMClassMerge URMPinnedChains URMCodeFibers URMRankLoss \
        URMClassProjection URMProfile URMProfileMerge \
        URMChoice URMRecurrence URMReadout URMProgram URMReachable \
        URMSize URMVisits URMSchedule URMSlotRead URMPinTransport URMSurvivors \
        URMInsertRanks URMProfileHistory URMProfileBranches URMProfileProgram \
        URMBlockPerm URMPullback URMMaskSplit \
        URMContributions URMCoverage URMSelection \
        URMHistory URMHistorySize URMEmptyScan URMActivity URMArithmetic URMBitBounds \
        URMCollectionCost URMTermBudget URMPartialBuckets URMTemporary URMStorage URMValueCalls \
        URMSearchCost URMBatches \
        URMBatchCount URMRootMass URMScoreCells URMRootReduction URMProfileCensus URMCensusSolver \
        URMMaskFamily URMPartition URMForcedSelection \
        URMActiveReverse URMGuided URMFixedLevels \
        URMEraseWeights URMGuidedSolver \
        URMDecoders URMSourceSlots URMRowNames URMJoinView URMEdgeView \
        URMCutSafety \
        URMCutBoundary URMCutGlue \
        URMCutUnion URMCutBlocks \
        URMCutRename URMCutPack URMCutScan \
        URMCutMove URMCutRep \
        URMCutAlign URMCutJoin \
        URMCutSingle URMCutEdge \
        URMCutIntro URMCutSound \
        URMCutWitness \
        URMCutCodes URMCutGuards \
        URMCutFollow \
        URMCutComplete \
        URMCutOptimum \
        URMCutSource \
        URMIncTests \
        URMIncLocal \
        URMIncContract \
        URMIncTrace \
        URMIncBranch \
        URMIncUnique \
        URMIncNames \
        URMIncPack \
        URMIncScan \
        URMIncBlocks \
        URMIncLift \
        URMIncSlots \
        URMIncSource \
        URMIncJoin \
        URMIncEdge \
        URMIncIntroTrace \
        URMIncForgetSlots \
        URMIncForget \
        URMIncRebase \
        URMIncLineage \
        URMIncIntro \
        URMIncVertices \
        URMIncEdges \
        URMIncMerge \
        URMIncProgram \
        URMIncRep \
        URMIncFollow \
        URMIncMembership \
        URMLevelOrder \
        URMLevelRoute \
        URMLevelMix \
        URMLevelSame \
        URMLevelBook \
        URMLevelChoices \
        URMLevelCodes \
        URMLevelPoints \
        URMLevelFrame \
        URMLevelIntro \
        URMLevelJoin \
        URMLevelUnary \
        URMLevelProgram \
        URMLevelDense \
        URMLevelSolver \
        URMRadixMap \
        URMRadixDigits \
        URMRadixSolve \
        URMOracle URMIndex \
        URMLevelIndex \
        URMRadixIndex \
        URMRadixWork \
        URMRadixStorage \
        URMRadixAdder \
        URMRadixProduct \
        URMRadixGates \
        URMRadixScore \
        URMRadixScoreValue \
        URMRadixScoreRows \
        URMRadixScoreTable \
        URMRadixScoreFields \
        URMStaticGates \
        URMStaticTerm \
        URMStaticRows \
        URMStaticPlan \
        URMStaticRange \
        URMStaticDAG \
        URMStaticGroup \
        URMStaticShape \
        URMStaticCost \
        URMStaticCode \
        URMStaticScan \
        URMStaticSolver \
        URMRoutingMux \
        URMRoutingPin \
        URMRoutingBlock \
        URMRoutingLayout \
        URMRoutingTape \
        URMRoutingCost \
        URMRoutingInput \
        URMRoutingSolver \
        URMRoutingFields \
        URMRoutingScalar \
        URMRoutingProbe \
        URMRoutingCount \
        URMRoutingBalance \
        URMRoutingWalk \
        URMRoutingMaps \
        URMRoutingInverse \
        URMRoutingIndex \
        URMAssemblyRef \
        URMAssemblyJobs \
        URMAssemblyExpand \
        URMAssemblyInsert \
        URMAssemblyCollect \
        URMAssemblyTree \
        URMAssemblyMachine \
        URMAssemblyTape \
        URMAssemblyOrder \
        URMAssemblySelectors \
        URMAssemblyStream \
        URMAssemblyCost \
        URMSequentialBits \
        URMSequentialSweep \
        URMSequentialProgram \
        URMSequentialEval \
        URMSequentialProbe \
        URMSequentialWalk \
        URMSequentialIndex \
        URMSequentialSolver \
        URMSequentialCost \
        URMSequentialGuard \
        URMSequentialInput \
        URMSequentialChecked \
        URMKeyBitsFields \
        URMKeyBitsRow \
        URMKeyBitsEquality \
        URMKeyBitsScan \
        URMKeyBitsGather \
        URMKeyBitsBudget \
        URMKeyBitsTotal \
        URMCanonPins \
        URMCanonRead \
        URMCanonTests \
        URMCanonOrbit \
        URMCanonSelect \
        URMCanonKey \
        URMCanonCost \
        URMCanonInsert \
        URMCanonGather \
        URMCanonRaw \
        URMCanonIncoming \
        URMCanonNode \
        URMCanonTotal \
        URMCanonStep \
        URMCanonRoot \
        URMDenseCompact \
        URMDenseOrder \
        URMDenseMembership \
        URMSelectorCodes \
        URMSelectorPins \
        URMSelectorStream \
        URMSelectorCost \
        URMDenseColumns \
        URMDenseBank \
        URMDenseLayout \
        URMDenseStream \
        URMDenseSolver \
        URMDenseTotal \
        URMDenseEndpoint \
        URMDenseIntroductions \
        URMDensePrepare \
        URMLinkCounter \
        URMLinkOperand \
        URMLinkWrite \
        URMLinkJobs \
        URMLinkTable \
        URMLinkGather \
        URMLinkSeeds \
        URMLinkScript \
        URMLinkTree \
        URMLinkRoot \
        URMLinkTags \
        URMLinkStreams \
        URMLinkTotal \
        URMLinkFields \
        URMLinkReader \
        URMLinkGroups \
        URMLinkSize \
        URMLinkReplay \
        URMProducerSelect \
        URMProducerTable \
        URMProducerGroups \
        URMProducerLayers \
        URMProducerTree \
        URMProducerSchedule \
        URMProducerCost \
        URMProducerReader \
        URMProducerLength \
        URMProducerTriangle \
        URMProducerTags \
        URMProducerDense \
        URMProducerInput \
        URMProducerSolver \
        URMProducerBudget \
        URMAllocationBank \
        URMAllocationLookup \
        URMAllocationUpdate \
        URMAllocationTag \
        URMAllocationTree \
        URMAllocationCorrect \
        URMAllocationReader \
        URMAllocationInput \
        URMAllocationSolver \
        URMAllocationBudget \
        URMGrowthRules \
        URMGrowthFields \
        URMGrowthExecution \
        URMGrowthTotal \
        URMGrowthInput \
        URMGrowthUniform \
        URMForestPriority \
        URMForestEarlier \
        URMForestPath \
        URMForestMatrix \
        URMForestScore \
        URMForestMask \
        URMForestGuard \
        URMForestNumbered \
        URMForestPresence \
        URMForestParity \
        URMForestProjection \
        URMForestMatching \
        URMForestMinimum \
        URMForestRankCount \
        URMForestRankArray \
        URMForestRankRow \
        URMForestAddress \
        URMForestGather \
        URMForestPorts \
        URMForestColumns \
        URMForestReadColumns \
        URMForestGatherEntry \
        URMForestDelete \
        URMForestRedirect \
        URMForestReplay \
        URMForestFirstName \
        URMForestDegree \
        URMForestCandidate \
        URMForestStrongest \
        URMForestCommand \
        URMForestRound \
        URMForestRounds \
        URMForestReadFrame \
        URMForestCompress \
        URMForestReduction \
        URMForestEmit \
        URMForestSlots \
        URMForestFeed \
        URMCodeLayout \
        URMCodeWheel \
        URMCodeCycle \
        URMCodeProduct \
        URMCodeTrace \
        URMCodeClock \
        URMCodeWires \
        URMCodeTape \
        URMCodeStream \
        URMCodeWriter \
        URMCodeRaw \
        URMCodePacket \
        URMCodeFilter \
        URMCodeBounded \
        URMCodePassing \
        URMCodeDrain \
        URMCodeCompact \
        URMCodeSweep \
        URMCodeBank \
        URMCodePump \
        URMCodePumpTrace \
        URMCodeStack \
        URMCodeRoom \
        URMTableFields \
        URMTableTape \
        URMTableTurn \
        URMTableRewind \
        URMTableCost \
        URMTableScratch \
        URMTableQuery \
        URMTableProbeBit \
        URMTableProbeFrame \
        URMTableProbeCounts \
        URMCounterPass \
        URMCounterReturn \
        URMCounterPorts \
        URMCounterAdapter \
        URMTableCounter \
        URMTableWordLoops \
        URMWidthHalf \
        URMWidthSeed \
        URMWidthBank \
        URMTableWordFrame \
        URMTableRawTags \
        URMTableRawFixed \
        URMTableTagWriter \
        URMTableTagFields \
        URMTableTagColumns \
        URMFusedPorts \
        URMDispatchTree \
        URMDispatchSize \
        URMDispatchCopy \
        URMDispatchPorts \
        URMTableRawFetch \
        URMTableRelay \
        URMTableChildTurn \
        URMTableProbeSplit \
        URMTableProbe \
        URMTableWordProbe \
        URMTableBuffer \
        URMTableSearch \
        URMTableInsert \
        URMTableProbePrice \
        URMTableWordSearch \
        URMTableStack \
        URMTableTotals \
        URMTableWordStack \
        URMTableBalance \
        URMTableCollection \
        URMTableWordPrice \
        URMTableRawStack \
        URMTableRawPrice \
        URMTableSpace \
        URMTableRawTotals \
        URMTableChildRewind \
        URMTableLive \
        URMTableProbeSpace \
        URMCodeDensity \
        URMCodeRestriction \
        URMCodeMasked \
        URMCodePadded \
        URMCodeSides \
        URMCodeGates \
        URMCodeSource \
        URMCodePayload \
        URMCodeBitCost \
        URMCodeAdmission \
        URMCodeAccepted \
        URMCodeAllowance \
        URMTableRawRoom \
        URMForestTrialCost \
        URMForestUnary \
        URMForestJoin \
        URMTableRawVisits \
        URMForestGroups \
        URMTableBudget \
        URMForestActivate \
        URMForestInsertBatch \
        URMForestAcross \
        URMTablePairs \
        URMTableChildCost \
        URMTableChildVisits \
        URMTableStore \
        URMStreamWriter \
        URMStreamBlock \
        URMStreamChildGroups \
        URMStreamPairs \
        URMStreamChildPairs \
        URMStreamTrials \
        URMStreamCodes \
        URMStreamEdges \
        URMStreamNode \
        URMForestProducer \
        URMTableChildPrice \
        URMTableTagPrice \
        URMStreamTree \
        URMStreamWordNode \
        URMStreamWordBatch \
        URMStreamWordTree \
        URMStreamFields \
        URMStreamTagLink \
        URMStreamTagReserve \
        URMStreamLink \
        URMForestInput \
        URMForestWordInput \
        URMStreamPrice \
        URMStreamMarks \
        URMStreamMarkHead \
        URMStreamFrameRows \
        URMStreamMarkFields \
        URMStreamMarkDevice \
        URMStreamMarkSpace \
        URMStreamFrameCost \
        URMStreamMarkCost \
        URMStreamMarkPeak \
        URMStreamMarkGroups \
        URMStreamMarkVisits \
        URMStreamMarkBudget \
        URMStreamReturnSpace \
        URMStreamReturnTape \
        URMStreamFrameNode \
        URMStreamSavedFields \
        URMStreamSavedCost \
        URMStreamReturnStep \
        URMStreamReturnRun \
        URMStreamReturnStop \
        URMStreamFrameLink \
        URMStreamReturnLink \
        URMForestFrameInput \
        URMForestFramePrepare \
        URMForestSavedInput \
        URMForestUniform \
        URMForestSolver \
        URMSpoolBits \
        URMSpoolBank \
        URMSpoolGroups \
        URMSpoolTrials \
        URMSpoolCodes \
        URMSpoolScan \
        URMSpoolArchive \
        URMSpoolLayer \
        URMSpoolTree \
        URMSpoolInput \
        URMSpoolUniform \
        URMSpoolSolver \
        URMSpoolHead \
        URMSpoolExtent \
        URMOperandWord \
        URMOperandWrite \
        URMOperandRead \
        URMOperandSpace \
        URMOperandDepth \
        URMJobCode \
        URMJobLoop \
        URMJobPairs \
        URMOperandStep \
        URMOperandRun \
        URMOperandStop \
        URMOperandLink \
        URMOperandInput \
        URMOperandSolver \
        URMOperandUniform \
        URMJobArity \
        URMJobSpace \
        URMJobTree \
        URMJobMeter \
        URMJobTrace \
        URMJobInput \
        URMJobUniform \
        URMIndexFormat \
        URMIndexDrain \
        URMIndexProbe \
        URMIndexWrite \
        URMIndexSearch \
        URMIndexLoop \
        URMIndexGather \
        URMIndexExtent \
        URMIndexBound \
        URMIndexStep \
        URMIndexRun \
        URMIndexQuery \
        URMIndexLookup \
        URMIndexRoot \
        URMIndexExecute \
        URMIndexLink \
        URMIndexInput \
        URMIndexBudget \
        URMIndexUniform \
        URMIndexSolver \
        URMForestRankCheck \
        URMForestRecountUnary \
        URMForestRecountPlan \
        URMForestRecountRoot \
        URMForestRecountIndex \
        URMAttachFeed \
        URMAttachSeeds \
        URMAttachStage \
        URMAttachScan \
        URMAttachJoin \
        URMAttachAllowance \
        URMAttachBound \
        URMAttachStep \
        URMAttachRun \
        URMAttachTrace \
        URMAttachLink \
        URMAttachInput \
        URMAttachBudget \
        URMAttachUniform \
        URMAttachSolver \
        URMAttachKeys \
        URMAttachGroups \
        URMAttachFull \
        URMAttachAligned \
        URMAttachReleased \
        URMAttachSpace \
        URMFusedBank \
        URMFusedSpace \
        URMFusedSink \
        URMFusedFold \
        URMFusedPayload \
        URMFusedSeeds \
        URMFusedUnary \
        URMFusedRight \
        URMFusedJoin \
        URMFusedReady \
        URMFusedStep \
        URMFusedTrace \
        URMFusedPrefix \
        URMFusedExecute \
        URMFusedInput \
        URMFusedSolver \
        URMFusedUniform \
        URMFusedWidth \
        URMFusedDelivery \
        URMFusedBudget \
        URMFusedTotal \
        URMHandoffPop \
        URMHandoffFold \
        URMHandoffBranches \
        URMHandoffRoot \
        URMHandoffStop \
        URMHandoffReserve \
        URMHandoffUnary \
        URMHandoffRestore \
        URMHandoffJoin \
        URMHandoffState \
        URMHandoffFields \
        URMHandoffStep \
        URMHandoffSample \
        URMHandoffLink \
        URMHandoffInput \
        URMHandoffSolver \
        URMHandoffSpace \
        URMHandoffCost \
        URMHandoffTree \
        URMHandoffBudget \
        URMHandoffTotal \
        URMHandoffShape \
        URMHandoffInvariant \
        URMHandoffExact \
        URMDispatchSuffix \
        URMDispatchMarked \
        URMDispatchHeader \
        URMDispatchCount \
        URMDispatchTraffic \
        URMDispatchBudget \
        URMDispatchTotal \
        URMCounterRows \
        URMCounterTree \
        URMCounterInput \
        URMCounterTotal \
        URMWidthCalls \
        URMWidthBudget \
        URMWidthTotal \
        URMHeadRead \
        URMForwardOffset \
        URMForwardRank \
        URMForwardWalk \
        URMHeadMux \
        URMHeadSweep \
        URMHeadPick \
        URMHeadPlug \
        URMHeadBlock \
        URMHeadPort \
        URMHeadCycle \
        URMHeadProgram \
        URMHeadRelease \
        URMHeadEval \
        URMHeadQuery \
        URMHeadWalk \
        URMHeadPrice \
        URMHeadGuard \
        URMHeadControl \
        URMHeadBudget \
        URMHeadSolver \
        URMHeadTotal \
        URMHeadFormula \
        URMBestOracle; do
      lean --trust=0 -M 49152 --root="$2" -o "$1/$file.olean" "$2/$file.lean"
    done
  ' _ "$olean_dir" "$dir"
)
export PYTHONDONTWRITEBYTECODE=1
for file in urm-treewidth-replay.py urm-kruskal-compression-audit.py urm-boundary-dp-audit.py \
    urm-signed-count-replay.py urm-signed-euler-audit.py urm-signed-join-tiny.py \
    urm-nice-audit.py urm-transition-audit.py urm-slot-audit.py urm-fiber-audit.py urm-class-audit.py \
    urm-profile-audit.py urm-original-audit.py urm-cut-audit.py urm-level-audit.py urm-incidence-audit.py \
    urm-lineage-audit.py urm-radix-audit.py \
    urm-gate-audit.py urm-score-audit.py urm-static-audit.py urm-routing-audit.py \
    urm-routing-index-audit.py urm-assembly-audit.py urm-sequential-audit.py urm-key-bits-audit.py \
    urm-canonical-bits-audit.py urm-layout-audit.py urm-link-audit.py \
    urm-producer-audit.py urm-allocation-audit.py urm-forest-audit.py \
    urm-projection-audit.py urm-matching-audit.py urm-reindex-audit.py \
    urm-gather-audit.py urm-compression-audit.py urm-code-audit.py urm-table-scan-audit.py \
    urm-stream-audit.py urm-trial-audit.py urm-spool-audit.py urm-operand-audit.py urm-job-audit.py \
    urm-index-tape-audit.py urm-attach-audit.py urm-fused-audit.py urm-handoff-audit.py \
    urm-dispatch-audit.py urm-counter-tape-audit.py urm-width-bank-audit.py urm-forward-audit.py; do
  python3 "$dir/$file"
done
