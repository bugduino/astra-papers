# Small exact checks

Run `python3 -B check.py` here with Python 3.10 or later and compare with [checks.txt](checks.txt). No extra packages are required.

For each of five encodings, the script enumerates all 16 binary two-by-two matrices and 16 two-column queries. It minimizes certificates by subset enumeration and mean decoder cost by dynamic programming over all splits. Each row of the output gives exact means over the 256 pairs. The examples include an invertible nonlinear permutation, a redundant nonlinear encoding, a single middle-layer flag, and the number of ones in free storage.

The script also checks graph loss under merging, the baseline one-step contraction on every eligible hidden set, disjointness of padded leaves in the ambient cube, and the small-fiber bound with a half exponent for those decoder trees. The dimensions are small enough that the baseline cutoff retains only singleton fibers. These tests do not establish the asymptotic results.
