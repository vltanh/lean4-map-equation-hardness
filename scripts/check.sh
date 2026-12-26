#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by)\b' MapEquation.lean MapEquation/*.lean Palomar/Solution.lean; then
  exit 1
fi
for test in check relative hierarchy centroid degree_two walk approximation; do
  python3 "scripts/checks/$test.py"
done
