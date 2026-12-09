#!/usr/bin/env bash
# Usage: MATHLIB_ROOT=/path/to/mathlib bash verify-seven-middle.sh
set -euo pipefail
project=$(cd "$(dirname "$0")" && pwd)
cd "${MATHLIB_ROOT:?Set MATHLIB_ROOT to the pinned Mathlib checkout}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake env bash -euc '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$2"
  for file in BorsukSevenWidthCorners BorsukSevenWidthSimplex BorsukSevenSimplexWeights BorsukSevenWidthPatterns BorsukSevenWidthAssembly AcuteCorner AcuteAxis AcuteClosed AcuteInitial AcuteCover AcuteAssembly LensTransfer BorsukNormalized BorsukAcuteBlocks BorsukStrict AcuteSixCore AcuteSixCross AcuteSixScores AcuteSixOriginal AcuteSixInitial AcuteSixTransfer AcuteSixParity AcuteSixPairs AcuteSixCover BorsukRows BorsukSixAxisStart BorsukSixHalfScalar BorsukSixHalfCore BorsukSixLowerHalf LensEightScalar BorsukSixLensLow BorsukSixLensHigh BorsukSixDirectedScalar BorsukSixDirectedHalf BorsukSixDirectedAxis BorsukSixLowCover BorsukSixRaisedBasic BorsukSixExtras BorsukSixDirections BorsukSixAngular BorsukSixPairsFinal BorsukSixTheorem BorsukSevenSmallScalar BorsukSevenSmall BorsukSevenPlus BorsukSevenDeletedAxis BorsukSevenUnitAngular BorsukSevenPlusCombined BorsukSevenXMove BorsukSevenXCoreBox BorsukSevenXCoreTree BorsukSevenXCoreData BorsukSevenXCoreAngular BorsukSevenMinusKeep BorsukSevenMovedScalars BorsukSevenMovedProfiles BorsukSevenOldQ BorsukSevenOldP BorsukSevenOldX BorsukSevenFirstAxis BorsukSevenYReassign BorsukSevenAngularViews BorsukSevenAngularCells BorsukSevenAngularCover BorsukSevenPlacement BorsukSevenContactGram BorsukSevenContactBand BorsukSevenGramWidth BorsukSevenChartWidth BorsukSevenChartEnvelopes BorsukSevenLensChart BorsukSevenUnsafeCutoffs BorsukSevenUnsafeHeight BorsukSevenReassignBounds BorsukSevenLensMixed BorsukSevenFgamma BorsukSevenRetainedAxis BorsukSevenMiddlePairs BorsukSevenMixedClosure BorsukSevenCompletePairs BorsukSevenUniformCover BorsukSevenUniformPieces BorsukSevenMiddleChart BorsukSevenMiddleAssembly BorsukSevenMiddleContactChart BorsukSevenPlacedContact BorsukSevenContactNormal BorsukSevenTwoAxes BorsukSevenMiddleEuclidean; do
    printf '\nChecking %s.lean\n' "$file"
    lean -j1 -o "$1/$file.olean" "$file.lean"
  done
' _ "$out" "$project"
