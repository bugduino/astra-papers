# Finite checks for Study 024

Run from this directory with Python 3.10 or later and GCC with C++17 support. Python uses only the standard library. Leave assertions enabled.

```sh
set -eu
out=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -pedantic cuts.cpp -o "$out/cuts"
"$out/cuts" > "$out/cuts.txt"
diff -u cuts.txt "$out/cuts.txt"
python3 -B verify.py > "$out/verify.txt"
diff -u verify.txt "$out/verify.txt"
python3 -B noise.py > "$out/noise.txt"
diff -u noise.txt "$out/noise.txt"
```

Each diff should be empty.

- [cuts.cpp](cuts.cpp) enumerates 36 tilings and 7,852,453 balanced cuts on the 4 by 4 board modulo exchange of colors. For each size of the smaller side it finds the largest number of tilings that agree on all the vertices covered by that side. The output gives a witness in hexadecimal. Visit vertices in row order, numbering outgoing edges right then down. The least significant bit is index zero. These classes use **all** mixed vertices. The proof needs only a separated subset.
- [verify.py](verify.py) reads the supplied [cuts.txt](cuts.txt) and recounts the five witness classes by a separate recursion. It compares weighted matching counts to the leading coefficients in the diamond algorithm. It checks edge probabilities, inverse decay and selected deletion determinants on 2, 4, 6 and 8 boards. The final rows give integer enclosures for the probability of avoiding a middle seam on selected boards through width 96. A seam alone does not test arbitrary colorings.
- [noise.py](noise.py) enumerates diagonal classes through width 6. It tests the two-board statistic on every pair of 2 by 2 observations, checks the weighted row construction for positive and zero evidence factors, and compares two exact calculations of the squared distance relative to the background law in Section 8 for complete graphs on 3, 4 and 5 vertices.

The outputs in [verify.txt](verify.txt) and [noise.txt](noise.txt) use exact arithmetic. These tests do not establish the asymptotic bounds, stability under all perturbations or novelty.
