# Finite checks

Run these commands from this directory using Python 3.10 or later, with assertions enabled. The scripts use the standard library. The [recorded outputs](expected/) include examples where a stronger conjectured identity fails. These are intentional tests of the limits of the argument.

    set -e
    for script in *.py
    do
        name=$(basename "$script" .py)
        python3 "$script" > "$name.out"
        diff -u "expected/$name.txt" "$name.out"
    done

| Files | What they exercise |
|---|---|
| [scores](scores.py) | The two score inequalities, subset capacities and counting by intersection size on five vertices. Small capacity bases deliberately exercise saturation. |
| [spreadsource](spreadsource.py), [detlift](detlift.py) | Posterior identities, averaging and projection estimates on finite examples. |
| [fulllifting](fulllifting.py), [fullsimulation](fullsimulation.py) | Mask selection, flow, repeated sampling and the failure of pointwise domination when conditional information is retained. |
| [dagmove](dagmove.py), [dagproof](dagproof.py), [dagswitch_history](dagswitch_history.py) | Local changes of rectangle, ordered sampling and compatibility of earlier and later histories. |
| [fullclique](fullclique.py) | The erasure game on small lists and the graph reduction. |
| [match_groups](match_groups.py), [match_masks](match_masks.py) | Ordered tags, the decoder, forbidden edges with dependent data and the effect of conditioning. |

These tests do not establish the general sampling theorems, the lifting results or the circuit lower bounds.
