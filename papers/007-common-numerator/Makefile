# Old commands remain valid. Study 005 owns the source and build.
.PHONY: pdf check deps proof clean

pdf:
	$(MAKE) -C ../005-weighted-counts pdf
	cp ../005-weighted-counts/paper.pdf paper.pdf

check deps proof clean:
	$(MAKE) -C ../005-weighted-counts $@
