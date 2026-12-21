#!/usr/bin/env bash
# Run after building the pinned Study 010 and its Study 008 dependency.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$1" && pwd)
early=$(cd "$base/../../008-additions-and-comparisons/lean" && pwd)
packages=${2:-"$base/.lake/packages"}
packages=$(cd "$packages" && pwd)
cd "$base"
lean --version | grep -F 'version 4.19.0'
for study in "$base" "$early"; do
  (cd "$study" && sha256sum --quiet -c SHA256SUMS)
done
printf '%s  %s\n' 835a493deecfb48bafa37c59f27aaf01002e5c16e7288718f659b796f8bf293c "$base/SHA256SUMS" \
  99fd1ebadd83d2a97aa0ef07c7222246564a7ffb1d49f7ff3fbf1bb35ae0edc8 "$early/SHA256SUMS" |
  sha256sum --quiet -c -
test -f "$base/.lake/build/lib/lean/Study010.olean"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here"/lean/*.lean "$tmp/"
cp lean-toolchain "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:$base/.lake/build/lib/lean:$early/.lake/build/lib/lean"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if test -d "$dir"; then export LEAN_PATH="$LEAN_PATH:$dir"; fi
done
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
# Dependencies here are the single-module imports in this directory.
# Lake has already provided all external modules. No stale local objects.
for f in *.lean; do
  while read -r name; do
    if [[ -f "$name.lean" ]]; then
      printf '%s.olean: %s.olean\n' "${f%.lean}" "$name"
    fi
  done < <(awk '$1 == "import" {print $2}' "$f")
done > graph.mk
cat >>graph.mk <<'RULES'
.PHONY: all
all: $(patsubst %.lean,%.olean,$(wildcard *.lean))
%.olean: %.lean
	@echo "Checking $<"
	@lean -s65536 -o "$@" "$<"
RULES
make --no-print-directory -f graph.mk -j "${RUNTIME_JOBS:-2}" --output-sync=target all
echo 'All extension modules passed.'
