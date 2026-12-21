#!/bin/bash
# Keeps the proofs running: rebuilds whenever a .lean file changes and says what broke.
#   scripts/watch.sh          run until stopped
#   scripts/watch.sh --once   one check, for hooks and scripts (exits 1 if anything is broken)
# The latest result is always in check.log.
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"

check() {
  # One build at a time: the watcher and a check by hand would trip over each other.
  local tries=0
  until mkdir .lake/checking 2>/dev/null; do
    kill -0 "$(cat .lake/checking/pid 2>/dev/null)" 2>/dev/null || { tries=$((tries+1)); [ $tries -gt 5 ] && rm -rf .lake/checking; }
    sleep 0.3
  done
  echo $$ > .lake/checking/pid
  build; local result=$?
  rm -rf .lake/checking
  return $result
}
build() {
  local out code f m
  # Every file under Arguments/ is imported, so nothing goes unchecked and nobody edits the list by hand.
  local listed
  if ! listed=$(python3 scripts/imports 2>&1); then
    out="error: couldn't write the import list: $listed"; code=1
  else
    out=$(lake build 2>&1); code=$?
  fi
  # Write everything out for viewers and programs, only when it holds.
  if [ $code -eq 0 ]; then
    f=$(lake env lean scripts/Export.lean 2>&1) || { out="error: couldn't write library.json: $f
$out"; code=1; }
  fi
  {
    if [ $code -eq 0 ]; then echo "HOLDS  $(date '+%F %T')"; else echo "BROKEN $(date '+%F %T')"; fi
    echo
    # Errors first, then the reports from Arguments.lean.
    printf '%s\n' "$out" | awk '/^(error|warning|info|ℹ|✔|✖|⚠|trace)/{p=/^error/} p'
    printf '%s\n' "$out" | awk '/^(error|warning|info|ℹ|✔|✖|⚠|trace|Build)/{p=/^info: Arguments\.lean/} p'
  } > check.log
  head -1 check.log
  [ $code -eq 0 ] || grep '^error' check.log
  return $code
}
stamp() { find Arguments Arguments.lean lakefile.toml sources scripts/Export.lean -type f -exec stat -f '%m %z %N' {} + | sort | cksum; }

if [ "$1" = "--once" ]; then check; exit $?; fi
last=""
while true; do
  now=$(stamp)
  if [ "$now" != "$last" ]; then check; last=$(stamp); fi
  sleep 2
done
