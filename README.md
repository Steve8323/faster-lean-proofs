# Faster Proofs in Lean 4

**A clean build of seven computational proofs fell from 8.893 s to 2.377 s.** The compiler changes the proofs that Lean receives. The unmodified Lean 4.36.0 kernel checks them with the same theorem statements and axiom dependencies as the direct version.

[Read the illustrated article](https://stevehou.com/work/faster-lean-proofs) · [See the seven goals](Checked/DirectSeven.lean) · [Inspect the optimized proof](generated/cold.lean) · [Download the timing data](builds.csv)

## Verify the release

Run this from the repository root with Python 3.10 or later. No additional packages, network access or Lean installation are needed for this step.

```sh
python3 -B verify.py
```

This checks the release hashes, regenerates the proof source, compares both sets of saved theorem types and axiom lists, and verifies the replay logs. It reconstructs all 40 combined builds and all 140 standalone builds from the recorded runs and tests that the verifier rejects 32 damaged copies. These checks establish internal consistency of the saved records. To run Lean yourself, follow the next section.

## Build and check the proofs

Use a Unix shell with [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and its `leanchecker` on your path. If you use Elan, the export keeps the pinned version active when scripts enter temporary directories. Each build needs a fresh directory name.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version
sh Margin/seven.sh direct-build direct
sh Margin/seven.sh optimized-build cold
python3 -B Margin/audit.py direct-build optimized-build
cmp direct-build/audit.json optimized-build/audit.json
python3 -B override_test.py
python3 -B Margin/test_transfer.py
```

Each directory contains the exact source in `Proof.lean` and a compiled module. The audit asks Lean to report each theorem type and its axioms and uses `leanchecker` to replay the module. The comparison should print nothing and exit successfully. The [override control](Checked/override_test.py) gives a function a deliberately incorrect executable implementation. Both methods must prove its logical answer and reject the executable answer. [Recorded output](Checked/override.log) comes from a separate Apple silicon correctness test. The final script checks a separate array and formatting example and rejects an incorrect character.

## Combined builds

Each row summarizes ten pairs on a single CPU Linux worker with 6 GiB of memory. The speedup divides the median direct time by the median optimized time. Order alternates, beginning with the optimized build. No pairs were dropped.

| Environment | Direct | Optimized | Speedup | Pairs ≥ 3× |
| --- | ---: | ---: | ---: | ---: |
| [Local Lean installation](Checked/results/margin/installed/suite.json) | 8.893 s | 2.377 s | 3.74× | 10/10 |
| [Lean from container image](Checked/results/margin/suite.json) | 9.669 s | 2.605 s | 3.71× | 9/10 |

The first pair on the image measured 2.9982×. The two workers differ in more than how Lean was installed. The measurement includes source generation, Lean startup, imports, definitions, helper proofs, kernel checking and file output. It excludes staging, directory creation, installation of Lean itself and independent audits. The OS file cache was left alone. Charging the measured 16.780 s Lean installation to each first build on the first worker would reduce that pair to 1.35×.

## Standalone builds

Each of these [140 builds](standalone.csv) compiled just one measured theorem in a fresh directory. The [runner](Checked/Margin/single_builds.py) selected one original query and passed the same four input files and imports to both methods. The source pass selected dependencies and generated any helper proofs inside the timer. No project output was reused. Timing began at Python process launch and ended when Lean exited with the compiled module on disk. Installing Lean, staging inputs, creating directories and independent audits are outside the timer.

A separate Linux worker used one CPU, 6 GiB of memory, one Lean thread and a local installation of Lean 4.36.0. Task order rotated, and each method ran first in five of the ten pairs for each task. All pairs count. Times below are medians in milliseconds. The ratio divides direct by optimized, and wins count pairs where the optimized build finished sooner.

| Task | Direct (ms) | Optimized (ms) | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| CRC-32 | 4,245.22 | 572.59 | 7.414× | 10/10 |
| SHA-256 | 3,094.49 | 1,257.41 | 2.461× | 10/10 |
| 64-bit adder | 796.93 | 442.02 | 1.803× | 10/10 |
| Binary tree | 598.45 | 393.17 | 1.522× | 10/10 |
| GCD | 253.93 | 239.68 | 1.059× | 6/10 |
| Mersenne | 275.65 | 270.38 | 1.019× | 6/10 |
| Override | 221.81 | 228.21 | 0.972× | 4/10 |

The tree build checks a proof for any insertion count, then applies it to 300 insertions. The 1 ms command reported in the combined build measured only the application. Every standalone build pays its own startup and proof costs, so adding the rows together would describe a different workload from the combined build.

The [records](Checked/results/margin/standalone.json) include each generated module, source hashes, process logs, timings, output sizes and audit results. For each task and method, the first compiled module was independently replayed with `leanchecker`. The [offline checks](Checked/Margin/check_single_builds.py) compare the compiled theorem types and axiom lists with the full-source control. Every build ran Lean's kernel.

Repeat from `Checked` on Linux using the pinned toolchain and an unused filename.

```sh
python3 -B Margin/single_builds.py --pairs 10 new-standalone.json
python3 -B Margin/check_single_builds.py new-standalone.json
```

## Final commands inside the combined build

| Goal | Direct command | Optimized command | Axioms in both |
| --- | ---: | ---: | --- |
| CRC-32 | 4,374.5 ms | 241 ms | Three |
| SHA-256 | 2,934.5 ms | 268.5 ms | Three |
| Binary search tree | 359 ms | 1 ms | None |
| 64-bit adder | 602.5 ms | 63 ms | Three |
| Mersenne identities | 30 ms | 29 ms | None |
| GCD | 19.5 ms | 5 ms | None |
| Implementation override | 1 ms | 1 ms | None |

These command medians come from the local installation. They exclude shared helper proofs paid for by the full build. The timer reports integer milliseconds. The last two columns of [the paired comparison](Checked/results/margin/comparison.txt) also cover the image. The Mersenne and override commands sometimes slowed down. The three standard axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What changed

The [compiler](Checked/Margin/bundle.py) selects rules by the shape of the source. It never times candidates to choose a proof. Compare [direct](generated/direct.lean) with [optimized](generated/cold.lean). Both use matched imports and a proof-only subset of the same input definitions. The separate [full-source control](generated/stock.lean) keeps the original executable definitions and is outside the headline ratios.

- [Word arithmetic](Checked/Margin/ColdWords.lean) lets Lean compute an indexed table entry directly and preserves 32-bit wraparound.
- [Array updates](Checked/Margin/ColdBytes.lean) encode words as fields of a natural number. A checked rule explains how reads change after a write, including when the write depends on earlier reads.
- [Tree induction](Checked/Margin/Law.txt) proves ordering, membership and the absence of an out-of-range key together. The timed theorem applies the resulting lemma to 300 insertions.
- [Carry propagation](Checked/Margin/Circuit.lean) supplies the adder rules.

This prototype accepts trusted, self-contained sources in a limited syntax. Check the output against the original statement, especially on new inputs. CRC-32 and SHA-256 check specific messages. The three modular identities alone do not prove primality. The seven benchmarks establish no speed guarantee for other Lean programs or AI proof search.

## Repeat the full experiment

From `Checked` on Linux, use the same toolchain as above. The first command runs ten alternating pairs, the full-source controls, an independent replay against all original definitions, changed workloads and extra examples. The last two commands repeat the isolated override comparison with three import and proof configurations. Choose fresh output names.

```sh
python3 -B Margin/retest.py --pairs 10 --extras new-suite.json
python3 -B Margin/check.py new-suite.json
python3 -B Margin/retest.py --comparison new-control.json
python3 -B Margin/check_override.py new-control.json
```

[Recorded checks](Checked/results/margin) include the two environments, additional examples, modified inputs, source manifests and replay results. The local installation is under `installed/`. The parent directory holds the image runs. In each `modal.json`, only measurement logs and the source digest are retained. The three [TinyVM benchmark files](TinyVM/source/TinyVM) supply the input programs. This release uses no TinyVM runtime, native proof certificate or additional axiom.

## License

[MIT](LICENSE) · Steven Hou
