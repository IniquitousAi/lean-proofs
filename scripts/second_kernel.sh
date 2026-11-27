#!/usr/bin/env bash
# Builds the two tools step 6 of check.sh needs, next to this repository in ../external, pinned to the same versions the
# GitHub Action (.github/workflows/verify.yml) builds:
#   nanoda_lib   the second, separately written kernel (Rust), commit d0a02cc   (needs cargo: https://rustup.rs)
#   lean4export  the exporter nanoda reads, tag v4.35.0                          (needs elan, like check.sh)
# Run it once before ./check.sh on a new machine or Codespace. Running it again only rebuilds what changed.
set -euo pipefail
cd "$(dirname "$0")/.."
NANODA_REV=d0a02cc
EXPORT_TAG=v4.35.0
mkdir -p ../external && cd ../external
if [ ! -d nanoda_lib ]; then git clone -q https://github.com/ammkrn/nanoda_lib.git; fi
git -C nanoda_lib checkout -q "$NANODA_REV"
if [ ! -d lean4export ]; then git clone -q --branch "$EXPORT_TAG" --depth 1 https://github.com/leanprover/lean4export.git; fi
if ! command -v cargo >/dev/null 2>&1; then
  echo "second_kernel.sh: cargo (Rust) is missing. Install it from https://rustup.rs, open a new shell, run this again."; exit 1
fi
(cd nanoda_lib && cargo build --release -q)
(cd lean4export && lake build)
echo "second_kernel.sh: nanoda ($NANODA_REV) and lean4export ($EXPORT_TAG) are built in ../external; now run ./check.sh"
