# Finite checks for Study 026

Run with Python 3.10 or later and NumPy (tested with 2.2.6). Keep assertions enabled.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B verify.py > current.txt
diff -u expected.txt current.txt
```

[The script](verify.py) compares a division-free subset transform with direct XOR convolution using integers, exhausts small binary tables for the distance obstruction, and checks the clipping inequality on seeded complex rectangular and square examples, including exact cancellation. It also checks selected constants and the schedule up to 499.

The selection test uses all signed pairs on four positions in place of the large Walsh family. This smaller pool has the required two covariance bounds. It runs both barriers for 262,144 steps at tolerance 1/256, taking the largest gap and a grid value near its midpoint. The scores, updates and eigenvalue checks are floating point. The program reconstructs the chosen weights as rational numbers, groups them by candidate, and checks the integer copy counts and rounding loss by exact arithmetic. Total grouped mass in this example exceeds three. Counting one rounded step weight per update without first accounting for dimension would give an invalid general budget.

These are checks of parts of the construction. They do not generate the full list, implement the conditional expectation algorithm or certify any universal theorem. Moment and SVD checks include floating-point comparisons. The rank tests are asymptotic and the last sign enumeration has an enormous fixed size.
