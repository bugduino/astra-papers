SHELL := /bin/sh
PDFLATEX ?= pdflatex
FLAGS = -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=.build
.PHONY: all pdf check deps proof clean

all: pdf check

pdf:
	mkdir -p .build
	$(PDFLATEX) $(FLAGS) paper.tex
	$(PDFLATEX) $(FLAGS) paper.tex
	$(PDFLATEX) $(FLAGS) paper.tex
	! grep -E 'undefined references|undefined citations|Overfull|^! |^LaTeX Warning|^Package .* Warning' .build/paper.log
	cp .build/paper.pdf paper.pdf

check:
	mkdir -p .build
	python3 code/check_paper.py > .build/examples.txt
	python3 code/grid_example.py >> .build/examples.txt
	python3 code/check_extension.py >> .build/examples.txt
	python3 code/check_prefix.py >> .build/examples.txt
	diff -u code/expected.txt .build/examples.txt
	cat .build/examples.txt

deps:
	cd lean && lake update && lake exe cache get

proof:
	cd lean && lake env python3 check/replay.py

clean:
	rm -rf .build lean/.build
