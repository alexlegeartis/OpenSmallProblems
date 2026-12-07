#!/bin/sh
set -eu
cd "$(dirname "$0")"
for pass in 1 2 3; do
    if [ -n "${PDFLATEX_FORMAT:-}" ]; then
        pdflatex -fmt "$PDFLATEX_FORMAT" -halt-on-error -file-line-error -interaction=nonstopmode note.tex
    else
        pdflatex -halt-on-error -file-line-error -interaction=nonstopmode note.tex
    fi
done
