#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../docs/paper"
out=../../.lake/paper
mkdir -p "$out"
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory="$out" main.tex > "$out/pass$pass.txt" || { tail -40 "$out/pass$pass.txt"; exit 1; }
done
if grep -En 'Overfull|undefined|multiply defined|Rerun to get|Warning:' "$out/main.log"; then
  exit 1
fi
pdfinfo "$out/main.pdf" | grep -E 'Title:|Author:|Pages:'
