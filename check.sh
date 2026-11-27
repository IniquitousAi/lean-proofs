#!/usr/bin/env bash
# One command an outside reader runs to check this whole repository:
#   0. stamps                               (every stamps/**/*.ots is committed; pushed too when STAMP_PUSH=1)
#   1. fetch Mathlib's prebuilt files      (lake exe cache get; skipped when manifest and toolchain match the last fetch)
#   2. source and text audit                (scripts/audit_source.sh: no sorry, admit, unsafe, extern, implemented_by,
#                                            native_decide or axiom declarations in LeanProofs/*.lean;
#                                            scripts/test_name.sh: public name spelled Humanities Helping Hands,
#                                            every text file valid UTF-8 with no mojibake)
#   3. build every proof                    (lake build)
#   4. restate the headline statements      (lake env lean VerifyAll.lean, then every #print axioms list must be a
#                                            subset of propext, Quot.sound, Classical.choice)
#   5. kernel replay                        (scripts/replay.sh: leanchecker replays every declaration of the LeanProofs
#                                            modules through Lean's kernel again, from the compiled .olean files)
#   6. second kernel                        (nanoda, in Rust, re-checks every headline theorem)
# Full output and the real wall-clock time go to AUDIT.log (rewritten each run). Each step reached, what it ran and the last
# line it printed, plus the whole run's result, are appended to runs/steps.jsonl (append only). Exit 0 only when every step passes.
# Every Lean command goes through `lake`, so elan picks the version pinned in lean-toolchain; no default toolchain
# (`elan default`) is needed, and `leanchecker` is the one bundled with that toolchain (nothing else to install).
set -euo pipefail
cd "$(dirname "$0")"

# Reads the AUDIT.log just written: one JSON line per step header reached (its last printed line is what it found; every step
# before the last one reached passed, since the run stops at the first failure), then one for the whole run.
log_steps() {
  mkdir -p runs
  awk -v at="$(date +%Y-%m-%dT%H:%M:%S%z)" -v rc="$1" -v secs="$2" '
    function esc(s) { gsub(/\\/, "\\\\", s); gsub(/"/, "\\\"", s); gsub(/[\001-\037]/, " ", s); return s }
    function row(ran, found, ok) { printf "{\"at\":\"%s\",\"script\":\"check.sh\",\"ran\":\"%s\",\"found\":\"%s\",\"result\":\"%s\",\"exit\":%d}\n", at, esc(ran), esc(found), ok ? "PASS" : "FAIL", ok ? 0 : rc }
    /^== commit: / { commit = substr($0, 12); next }
    /^== [0-9:]+ UTC  [0-9]+\/[0-9]+ / { if (ran != "") row(ran, last, 1); ran = $0; sub(/^== [0-9:]+ UTC  /, "", ran); last = ""; next }
    /^== (Wall-clock time|RESULT): / { next }
    NF { last = $0; any = $0 }
    END { if (ran != "") row(ran, last, rc == 0)
          row("check.sh (all steps)", "commit " commit ", " secs " s" (rc == 0 ? "" : "; stopped at: " any), rc == 0) }' AUDIT.log >> runs/steps.jsonl
}

if [ -z "${CHECK_INNER:-}" ]; then
  start=$(date +%s)
  set +e
  CHECK_INNER=1 bash "$0" "$@" 2>&1 | tee AUDIT.log
  status=${PIPESTATUS[0]}
  set -e
  end=$(date +%s)
  {
    echo "== Wall-clock time: $((end - start)) s (real, measured by check.sh from start to finish)"
    if [ "$status" -eq 0 ]; then echo "== RESULT: PASS (exit 0)"; else echo "== RESULT: FAIL (exit $status)"; fi
  } | tee -a AUDIT.log
  log_steps "$status" "$((end - start))"
  exit "$status"
fi

step() { echo; echo "== $(date -u +%H:%M:%S) UTC  $*"; }

if ! command -v lake >/dev/null 2>&1; then
  echo "check.sh: 'lake' not found. Install elan (https://github.com/leanprover/elan), open a new shell, run ./check.sh again."
  exit 1
fi

echo "== check.sh started $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "== commit: $(git rev-parse HEAD 2>/dev/null || echo unknown)$(git diff --quiet -- . ':(exclude)AUDIT.log' ':(exclude)runs' 2>/dev/null || echo ' (with uncommitted changes)')"
echo "== toolchain: $(cat lean-toolchain)"
echo "== mathlib (lake-manifest.json): $(grep -B6 '"name": "mathlib"' lake-manifest.json | grep '"rev"' | tr -d ' ,')"
echo "== lean: $(lake env lean --version)"

step "0/6 stamps: every stamps/**/*.ots is committed and pushed (nothing proven is ever lost)"
# An OpenTimestamps proof that exists only on this PC is a proof that can be lost. Untracked or modified .ots files, or a
# commit touching stamps/ that origin does not have yet, fail the run before the long steps start.
if git rev-parse --git-dir >/dev/null 2>&1 && [ -d stamps ]; then
  bad=$(git status --porcelain -uall -- stamps | grep '\.ots$' || true)
  if [ -n "$bad" ]; then echo "stamps: FAIL, .ots files not committed:"; echo "$bad"; exit 1; fi
  if git rev-parse '@{u}' >/dev/null 2>&1; then
    unpushed=$(git log '@{u}..HEAD' --name-only --pretty=format: -- stamps | grep '\.ots$' || true)
    # (stamp.py pushes stamps only with STAMP_PUSH=1)
    if [ -n "$unpushed" ] && [ "${STAMP_PUSH:-0}" = "1" ]; then echo "stamps: FAIL, .ots files committed but not pushed:"; echo "$unpushed"; exit 1; fi
    if [ -n "$unpushed" ]; then echo "stamps: committed; push off until Daniel decides on public repo"; fi
  fi
  if [ -z "${unpushed:-}" ]; then echo "stamps: every .ots under stamps/ is committed and pushed"; fi
fi

step "1/6 lake exe cache get"
# Skipped when the last fetch succeeded for this exact manifest and toolchain and Mathlib's build folder is still there
# (it took 188 s on 2026-10-28 with nothing to fetch). Delete .lake/cache-stamp to force a fetch.
want=$(cat lake-manifest.json lean-toolchain | git hash-object --stdin)
if [ -d .lake/packages/mathlib/.lake/build/lib ] && [ "$(cat .lake/cache-stamp 2>/dev/null)" = "$want" ]; then
  echo "cache: same manifest and toolchain as the last successful fetch ($want), Mathlib build present: skipped"
else
  lake exe cache get
  echo "$want" > .lake/cache-stamp
fi

step "2/6 source and text audit"
bash scripts/audit_source.sh
bash scripts/test_name.sh

step "3/6 lake build"
lake build

step "4/6 lake env lean VerifyAll.lean"
vs=0; out=$(lake env lean VerifyAll.lean 2>&1) || vs=$?   # (under set -e a failing lean used to stop the script here silently, 2026-11-04)
echo "$out"
if [ "$vs" -ne 0 ]; then echo "VerifyAll: lean exited $vs (output above; empty output means the process was stopped)"; exit 1; fi
flat=$(echo "$out" | tr '\n' ' ' | tr -s ' ')
if echo "$flat" | grep -qE '(^| )error:'; then echo "VerifyAll: Lean reported an error"; exit 1; fi
expected=$(grep -c '^#print axioms' VerifyAll.lean)
lists=$(echo "$flat" | grep -oE "depends on axioms: \[[^]]*\]" || true)
none=$( (echo "$flat" | grep -oE "does not depend on any axioms" || true) | grep -c . || true)
got=$(( $( (echo "$lists" | grep -c .) || true) + none ))
bad=$(echo "$lists" | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -vE '^(propext|Quot\.sound|Classical\.choice)?$' || true)
problems=$(grep -oE '^-- p[0-9]+_[A-Za-z0-9_]+' VerifyAll.lean | sort -u | grep -c . || true)
echo "VerifyAll: $problems Proven problems; $expected headline statements restated; $got axiom reports; axioms outside propext, Quot.sound, Classical.choice: ${bad:-none}"
if [ "$got" -ne "$expected" ] || [ -n "$bad" ]; then echo "VerifyAll: FAIL"; exit 1; fi

step "5/6 leanchecker: kernel replay of the LeanProofs modules"
# One module at a time (all at once peaked above 14 GB of memory), named from the source files so a stale .olean
# left in .lake/build by a deleted file is not mistaken for part of the project (replay.sh names them). LeanProofs.lean itself only imports.
# (Tried 2026-10-28: one leanchecker call for all 16 with LEAN_NUM_THREADS=2 still reached 90% of 32 GB in
#  under 5 minutes and was stopped; 4.35 starts one task per module at once and has no worker flag. The loop stays.
#  2026-10-29 04:5x: a group of only 5 small modules in one call also reached 90% and was stopped by safe_run, with the PC at
#  about 56% before Lean started: each module still loads its own Mathlib. Grouping does not fit on this PC.)
# (2026-10-29: replay took 77% of the 31 minutes. A module whose compiled file is byte for byte the one that
#  already passed this replay, on the same toolchain and Mathlib, and whose LeanProofs imports are also unchanged, is skipped
#  with its stamp printed: the same trust as step 1's cache skip, since the kernel replays exactly those bytes. FULL=1 replays
#  every module; a fresh checkout (the GitHub Action, any outside reader) has no stamps, so it always replays all of them.)
# (the loop lives in scripts/replay.sh; LANES=1, the default, is the same one-at-a-time loop as before)
bash scripts/replay.sh

step "6/6 nanoda: a second, independent kernel (Rust) checks every headline theorem"
# A proof stays Proven only when both kernels accept it: Lean's own (step 5) and nanoda, written separately in Rust
# (github.com/ammkrn/nanoda_lib), reading what lean4export writes. Only the headline theorems and everything they rest on are
# exported (a whole-Mathlib export is huge). Tools: ../external/nanoda_lib (cargo build --release) and ../external/lean4export
# (tag v4.35.0, lake build); scripts/second_kernel.sh builds both, the same way the GitHub Action does. A planted change to a
# proven number is refused (tested outside this repository; that test is not in it yet).
NANODA=../external/nanoda_lib/target/release/nanoda_bin; [ -x "$NANODA.exe" ] && NANODA=$NANODA.exe   # (pinned: nanoda d0a02cc)
EXPORT=../external/lean4export/.lake/build/bin/lean4export; [ -x "$EXPORT.exe" ] && EXPORT=$EXPORT.exe
[ -x "$NANODA" ] && [ -x "$EXPORT" ] || { echo "nanoda: not installed. Run bash scripts/second_kernel.sh once (it needs Rust: https://rustup.rs), then ./check.sh again."; exit 1; }
names=$(grep '^#print axioms' VerifyAll.lean | awk '{print $3}' | tr '\n' ' ')
mkdir -p .lake/nanoda
t0=$(date +%s)
lake env "$EXPORT" LeanProofs -- $names HHHStampRule > .lake/nanoda/headlines.ndjson
nout=$("$NANODA" scripts/nanoda.json < .lake/nanoda/headlines.ndjson 2>&1); ns=$?
echo "$nout" | head -3
if [ $ns -ne 0 ] || ! echo "$nout" | grep -q 'with no typechecker errors'; then echo "nanoda: FAIL (exit $ns)"; exit 1; fi
echo "nanoda: $(echo $names | wc -w) headline theorems and the stamp rule re-checked by a second kernel with no error ($(( $(date +%s) - t0 )) s)"
