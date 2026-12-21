PYTHON ?= python3
PDFLATEX ?= pdflatex
LATEXFLAGS = -halt-on-error -file-line-error -no-shell-escape -interaction=nonstopmode -output-directory=.build
IMPORTS = $(shell sed -n 's/^import Mathlib\./Mathlib./p' lean/*.lean runtime/lean/*.lean ../008-additions-and-comparisons/lean/*.lean | sort -u)

.PHONY: pdf check proof runtime deps clean

pdf: paper.tex
	mkdir -p .build
	$(PDFLATEX) $(LATEXFLAGS) paper.tex
	$(PDFLATEX) $(LATEXFLAGS) paper.tex
	$(PDFLATEX) $(LATEXFLAGS) paper.tex
	cp .build/paper.pdf paper.pdf

check:
	mkdir -p .build
	$(PYTHON) code/verify.py > .build/results.txt
	diff -u code/expected.txt .build/results.txt
	cat .build/results.txt

deps:
	cd lean && lake exe cache get $(IMPORTS)

proof:
	cd lean && lake build
	cd lean && lake env lean ../code/CheckStatements.lean

runtime: proof
	cd runtime && sha256sum --quiet -c SHA256SUMS && ./check.sh ../lean

clean:
	rm -rf .build
