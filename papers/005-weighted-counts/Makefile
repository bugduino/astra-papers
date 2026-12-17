PYTHON ?= python3
PDFLATEX ?= pdflatex
LATEXFLAGS = -halt-on-error -file-line-error -no-shell-escape -interaction=nonstopmode -output-directory=.build
IMPORTS = $(shell sed -n 's/^import Mathlib\./Mathlib./p' lean/*.lean | sort -u)

.PHONY: pdf check proof deps clean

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
	$(PYTHON) code/verify_common.py > .build/common.txt
	diff -u code/expected_common.txt .build/common.txt
	cat .build/common.txt

deps:
	cd lean && lake exe cache get $(IMPORTS)

proof:
	cd lean && lake build

clean:
	rm -rf .build
