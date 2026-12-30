# Finite checks for Study 022

From this directory run with Python 3.11 or later and assertions enabled. Only the standard library is needed.

```sh
python3 -B check.py > current.txt
diff -u expected.txt current.txt
```

[Program](check.py) · [Expected output](expected.txt) · [Paper](../paper.pdf)

- Try four price profiles on each labelled matroid on one through five elements. Verify the greedy comparison and the sum of the clipped contributions exactly.
- Build the series and linear systems of Appendix A over the field of four elements at level two. Recovered dimensions for pole orders 0 through 3 are 1, 1, 2 and 3. This tiny parameter choice tests the algorithm outside the large-block theorem.
- Check erasures, repeated positions and overlap recovery on a small genus-zero example. Compare marginal rounding and a single cap with direct enumeration on small inputs.
- Test rare survival on disjoint groups using integer weights, including a case retaining less than one part in two to the power 2,000. The negative numbers in the output bound base-two logs of fractions.
- Check a signed noise calculation for parity lists, the block inequalities at 456 parameter pairs, the worked four-element choice and exact rational instances of the noise bound.

These tests illustrate the calculations. They do not generate the full asymptotic family, verify the rank theorem or implement the large robust circuit.
