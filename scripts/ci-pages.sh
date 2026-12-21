#!/usr/bin/env bash

set -euo pipefail

lake build DifferentProofsBlueprint
# `lake lean` (not `lake env lean --run`) loads the native code of dependencies such as MD4Lean.
lake lean DifferentProofsBlueprintMain.lean -- --run DifferentProofsBlueprintMain.lean --output _out/site

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
