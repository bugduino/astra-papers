PYTHON ?= python3
PDFLATEX ?= pdflatex
LATEXFLAGS = -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=.build
IMPORTS = $(shell sed -n 's/^import Mathlib\./Mathlib./p' lean/*.lean | sort -u)

.PHONY: pdf check proof deps clean

pdf: paper.tex
	mkdir -p .build
	$(PDFLATEX) $(LATEXFLAGS) paper.tex
	$(PDFLATEX) $(LATEXFLAGS) paper.tex
	cp .build/paper.pdf paper.pdf

check:
	mkdir -p .build
	$(PYTHON) -B -s -E code/verify.py > .build/actual.txt
	diff -u code/expected.txt .build/actual.txt
	cat .build/actual.txt

deps:
	cd lean && lake exe cache get $(IMPORTS)

proof:
	cd lean && lake build

clean:
	rm -rf .build
