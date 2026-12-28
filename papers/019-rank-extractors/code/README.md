# Finite checks

Use Python 3.10 or later, standard library only, with assertions enabled. From this directory the following shell loop compares the output of each script to its recorded run.

    set -eu
    for test in *.py
    do
        python3 -B "$test" > current.txt
        diff -u "expected/$(basename "$test" .py).txt" current.txt
    done

The folded evaluation tests can take a little longer. The scripts use small dimensions and fixed seeds for sampled cases.

| Files | What they exercise |
|---|---|
| [frobrank](frobrank.py), [constants](frobrank_constant.py), [composition](frobrank_composition.py) | Finite-field specialization, mean loss estimates and projections through a quotient. |
| [ranktree](ranktree.py) | Small tree sampling and numerical profiles. |
| [delayed](delayed.py) | Exhaustive correction tests in dimension two, small filtrations, sampled histories and a toy model of dependent events. Of 4,096 square updates, 954 lower rank. |
| [foldcheck](linearlist_foldcheck.py), [localcheck](linearlist_localcheck.py), [constants](linearlist_constants.py) | Folded evaluation over extensions, small local instances and parameter bounds. |
| [simultaneous](simultaneous.py), [interpolation](simultaneous_interpolation.py) | Common projections, final quotient and interpolation for tuples. |

The scripts check ingredients and examples. They do not generate the full asymptotic list or establish the running time of the construction.
