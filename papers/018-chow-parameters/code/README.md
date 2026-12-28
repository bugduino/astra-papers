# Finite checks

Use Python 3.10 or later with the standard library. Run with assertions enabled.

    python3 entropy.py > entropy-current.txt
    diff -u entropy-expected.txt entropy-current.txt
    python3 construction.py > current.txt
    diff -u expected.txt current.txt

[entropy.py](entropy.py) computes the conditional count distribution with rational arithmetic and compares the average squared likelihood ratio with the geometric sum in Lemma 4.1 for five bias laws and one through six copies.

[construction.py](construction.py) checks the block budget for dimensions 14 through 100,000, constructs the matrices for dimensions 14 through 200 and five larger dimensions, and checks distinct flip labels whenever at most 16 auxiliary bits are needed. For 14, 15 and 16 bits it evaluates both rules on every input and computes every Chow coordinate, including the mean. The output numbers coordinates from zero, with the mean first. The proof uses indices starting at one.

These are checks of specific instances. The asymptotic claims use the written proof.
