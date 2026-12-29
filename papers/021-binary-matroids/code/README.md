# Small exact checks

Run with Python 3.10 or later in this directory. The script uses only the standard library.

```sh
python3 check.py > actual.txt
diff -u expected.txt actual.txt
```

- On the Fano plane the script enumerates all 28 bases and all 128 subsets, checks the two examples in the introduction, computes real rank by rational elimination and verifies the Walsh right inverse.
- The four-block test compares the number of failed checks in the binary map with the number of basis vectors outside each hyperplane. This is a small instance of the embedding in Section 8.
- The directed square uses one bit on each of eight directed edges on each side. It enumerates the cut inequalities and checks all 65,536 pairs of labelings against the DNF. For each matching term it checks both settings of its own fresh bit. The other fresh bits do not affect that term.
- The last test uses integer arithmetic on exponents for four values of $k$ and counts two small ground sets directly, including one where the 17-block cutoff matters.

The tiny examples illustrate particular identities. They are below the size hypotheses of the asymptotic theorems. See the [Lean development](../lean/README.md) for the general proofs.
