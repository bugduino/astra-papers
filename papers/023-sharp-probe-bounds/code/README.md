# Small cases for Study 023

Run from this directory with Python 3.10 or later. No third-party packages are needed.

```sh
python3 -B verify.py > current.txt
diff -u expected.txt current.txt
```

The [script](verify.py) uses integer bit masks over the binary field and rational comparisons. The [expected output](expected.txt) records the following checks.

1. Direct reading costs on sides 1 through 5, including the four-by-four example.
2. On two-by-two matrices, all 20,160 ordered binary bases and all 16 shifts, with one to four independent outer products. The script computes exact maximum radius-one ball counts by XOR convolution.
3. For each of two frequency bases, all 32,768 one-bit advice partitions up to exchanging the cell labels. On each cell and query, either guess by majority or optimize the choice of a first probe and then guess by majority on each branch. The resulting maximum correlations are 77/128 and 7/8 at budgets zero and one. The second projection upper bound on the square exceeds one in this small example.
4. For two blocks of shape one by two, all 1,380 unordered nonempty independent families and all 16 choices of the two vectors. Splitting the labels exhaustively between two lists and adding their ranks computes the maximum coverage. The strict lower-tail test in (1) checks the limiting value at each possible integer count. The last statistic measures the fraction below one quarter with two lists, a different test from (2), which permits four lists for these dimensions.

These are finite examples. They do not prove the asymptotic statements.
