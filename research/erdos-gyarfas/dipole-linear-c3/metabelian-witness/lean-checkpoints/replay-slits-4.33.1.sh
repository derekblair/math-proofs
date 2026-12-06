#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
lean=${1:-lean}
case "$lean" in
  /*) ;;
  */*) lean="$(pwd)/$lean" ;;
esac
cd "$root"
{ printf 'prelude\nimport Init.Prelude\nimport Init.Notation\nimport Init.Core\nimport Init.Tactics\nimport Init.Data.List.Basic\n'
  sed -E '/^(prelude|import [A-Z])/d' ReachableSquare.lean PointwiseAffine.lean SlitGeometry.lean FullSlits.lean
} | "$lean" --stdin
