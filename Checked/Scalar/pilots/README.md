# Arithmetic pilots

The [raw development records](../../results/scalar) include failed experiments. These short runs came from different workers. The first three timed prewritten Lean files on stock Lean. They excluded the compiler’s source pass. Use [the full study](../study.py) for end-to-end results.

| Record | Program in Checked/Scalar | Question |
| --- | --- | --- |
| peek.json | pilot.py | Does more explicit arithmetic save time, and does the term elaborate? |
| loops.json | loops.py | What recursor does Lean generate, and does a different one pass the first equivalence test? |
| exact.json | exact.py | Does the original equality instance help? Can the elaborator compare two copies of the original definition? |
| smoke.json | smoke.py | Does full unfolding handle recursive definitions? |
| check.json | sanity.py | Can open wrappers, the independent sum and the changed inputs all be verified? |

The first all-input comparison failed even on an unchanged copy. The restricted transparency setting kept definitions folded. Full unfolding could compare the inner functions, but expanding an entire fixed-fuel application exhausted the elaborator. The final checks compare each wrapper with the inner operation abstracted. The outputs of those checks are replayed by stock Lean.

A candidate that used `Nat.beq` directly was discarded. The final compiler keeps the original `BEq.beq` operation and its instance. It also keeps Lean’s course-of-values recursion.

To reproduce a pilot, use a separate copy of the release for each run. For `smoke` or `check` only, copy the files in the corresponding subdirectory here into that copy’s `Checked/Scalar` folder, replacing the newer files there. From that copy’s `Checked` folder run the listed Python program with a fresh output path, for example `python3 -B Scalar/sanity.py new-check.json`. Development scripts are outside the timed compiler. The archived files never replace the files used for the final study.
