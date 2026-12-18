# Faster Proofs in Lean 4

**The complete build measured 3.79× faster, including project setup.** CRC-32 was the only standalone benchmark above 3×. The override went from 149.39 to 134.60 ms (1.11×) by skipping the tactic parser. With identical imports it measured 0.96× in a separate control. All seven statements and axiom lists match the full-source Lean 4.36.0 control.

[Article](https://stevehou.com/work/faster-lean-proofs) · [Timings](focus.csv) · [Source compiler](Checked/Focus/emit.py) · [Original goals](Checked/DirectSeven.lean) · [Generated proofs](generated/focus-cold.lean) · [Records](Checked/results/focus/confirmed.json)

## Current results

Each standalone build starts with one theorem, the original four input files, no project outputs and a locally installed Lean. The combined build starts from the same files and all seven theorem statements. Times are medians of ten clean builds per method. The speedup divides direct by optimized. Wins count pairs where optimized took less time.

| Task | Direct (ms) | Optimized (ms) | Speedup | Wins |
| --- | ---: | ---: | ---: | ---: |
| CRC-32 | 5,065.39 | 682.98 | 7.417× | 10/10 |
| SHA-256 | 3,454.05 | 1,468.96 | 2.351× | 10/10 |
| Binary tree | 626.35 | 370.05 | 1.693× | 10/10 |
| 64-bit adder | 833.95 | 506.96 | 1.645× | 10/10 |
| Mersenne | 200.32 | 197.41 | 1.015× | 5/10 |
| GCD | 188.93 | 179.97 | 1.050× | 9/10 |
| Override | 149.39 | 134.60 | 1.110× | 10/10 |
| All seven together | 9,843.94 | 2,594.84 | 3.794× | 10/10 |

All ten combined pairs cleared 3×. The combined measurement pays for startup and imports once. The Mersenne goal generates identical Lean code in both methods, so its timing variation does not demonstrate a proof optimization.

### What changed

Both arms remove unused declarations and narrow imports by the features in the remaining source. The same input definition slice goes to the same unmodified Lean kernel. The [tree proof](Checked/Focus/Law.txt) proves insertion bounds, ordering and absence together by structural recursion. [Byte reads](Checked/Focus/ColdBytes.lean) use existing optional-access lemmas. No generated helper is prechecked or cached. Selection uses source syntax and never reads timing data.

For a small class of Boolean equalities, both methods spell out the operators. The direct proof uses `by decide +kernel`, which requires the tactic parser. A reflexivity proof needs only `Init.Prelude`. The executable override is retained. Both methods rejected its false answer. The separate override control ran all six method orders six times. Direct took 155.77 ms, the minimal import version 144.67 ms and the same reflexivity proof importing the direct tactic module 161.88 ms. The equal-import ratio was 0.962×, compared with 1.077× for the minimal import version.

### Can the smallest builds reach 3×?

The first empty-module diagnostic used a polling wait that could add delay. The CSV preserves those ten values, labeled separately. All benchmark builds captured output and used the same timer in both arms. To compare startup fairly, I repeated the three small direct builds and two probes on [a separate worker](Checked/results/focus/startup.json) using this [same timing method](Checked/Diagnostics/startup.py) for all five. These measurements do not enter the table above.

A fresh Lean process compiling an empty module took 62.18 ms, or 66.37 ms with just `Init.Prelude`. Neither probe includes the Python pass. The direct medians for override, GCD and Mersenne were 146.42, 189.14 and 202.20 ms. To hit 3×, their entire builds would have to fit into 48.81, 63.05 and 67.40 ms respectively. These costs depend on the machine and how Lean starts.

### Measurement and checks

One Linux x86-64 CPU worker used 6 GiB of memory, a local installation of Lean 4.36.0, one Lean thread and one import worker. Both methods use the same Python and Lean options. The clock starts before launching the Python source compiler and stops after Lean exits with compiled output. This includes reading and slicing the source, startup, imports, elaboration, every helper proof, kernel checking and writing the module. It excludes installing Lean, preparing inputs and empty directories, and separate audits. No project products were reused. The OS cache was left alone. Per-command instrumentation was removed on both sides.

The [runner](Checked/Focus/run.py) rotates standalone task order and alternates direct and optimized order within each task. Each method goes first five times. Combined builds follow the standalone series. No timed rows were discarded. The CSV contains 140 standalone, 20 combined, 108 additional override-control and 10 empty-module measurements. The main table uses only the 140 and 20. The earlier measurements below used other workers and a previous version of this source compiler. Compare the two methods within each experiment.

All builds pass through Lean's kernel. For each task and method, the first module also went through `leanchecker`, compiled statement comparison and an axiom audit. The [controls](Checked/Focus/controls.py) replay the optimized proof against the unpruned executable source, change names and workloads, test new arithmetic inputs and reject wrong override claims. The project is a prototype for trusted, self-contained inputs in a limited Lean dialect. New syntax may fail, and there is no speed guarantee for arbitrary proofs.

## Reproduce this version

From the repository root run `python3 -B verify.py` with Python 3.10 or later. This verifies hashes, generated proofs, audit records and timings offline. With the official Linux release of Lean 4.36.0 and `leanchecker` on PATH, use fresh output names for the following commands.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sh Focus/build.sh fresh-direct direct
sh Focus/build.sh fresh-optimized cold
python3 -B Margin/audit.py fresh-direct fresh-optimized
cmp fresh-direct/audit.json fresh-optimized/audit.json
python3 -B Focus/run.py --pairs 10 new-focus.json
python3 -B Focus/verify.py new-focus.json
python3 -B Diagnostics/startup.py new-startup.json
python3 -B Diagnostics/startup.py new-startup.json new-focus.json
```

## Previous version (v0.2.0)

The following results and instructions refer to the earlier compiler and saved data.

**A clean build of seven computational proofs fell from 8.893 s to 2.377 s.** The compiler changes the proofs that Lean receives. The unmodified Lean 4.36.0 kernel checks them with the same theorem statements and axiom dependencies as the direct version.

[Read the illustrated article](https://stevehou.com/work/faster-lean-proofs) · [See the seven goals](Checked/DirectSeven.lean) · [Inspect the optimized proof](generated/cold.lean) · [Download the timing data](builds.csv)

### Verify the release

Run this from the repository root with Python 3.10 or later. No additional packages, network access or Lean installation are needed for this step.

```sh
python3 -B verify.py
```

This checks the release hashes, regenerates the proof source, compares both sets of saved theorem types and axiom lists, and verifies the replay logs. It reconstructs all 40 combined builds and all 140 standalone builds from the recorded runs and tests that the verifier rejects 32 damaged copies. These checks establish internal consistency of the saved records. To run Lean yourself, follow the next section.

### Build and check the proofs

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

### Combined builds

Each row summarizes ten pairs on a single CPU Linux worker with 6 GiB of memory. The speedup divides the median direct time by the median optimized time. Order alternates, beginning with the optimized build. No pairs were dropped.

| Environment | Direct | Optimized | Speedup | Pairs ≥ 3× |
| --- | ---: | ---: | ---: | ---: |
| [Local Lean installation](Checked/results/margin/installed/suite.json) | 8.893 s | 2.377 s | 3.74× | 10/10 |
| [Lean from container image](Checked/results/margin/suite.json) | 9.669 s | 2.605 s | 3.71× | 9/10 |

The first pair on the image measured 2.9982×. The two workers differ in more than how Lean was installed. The measurement includes source generation, Lean startup, imports, definitions, helper proofs, kernel checking and file output. It excludes staging, directory creation, installation of Lean itself and independent audits. The OS file cache was left alone. Charging the measured 16.780 s Lean installation to each first build on the first worker would reduce that pair to 1.35×.

### Standalone builds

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

### Final commands inside the combined build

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

### What changed

The [compiler](Checked/Margin/bundle.py) selects rules by the shape of the source. It never times candidates to choose a proof. Compare [direct](generated/direct.lean) with [optimized](generated/cold.lean). Both use matched imports and a proof-only subset of the same input definitions. The separate [full-source control](generated/stock.lean) keeps the original executable definitions and is outside the headline ratios.

- [Word arithmetic](Checked/Margin/ColdWords.lean) lets Lean compute an indexed table entry directly and preserves 32-bit wraparound.
- [Array updates](Checked/Margin/ColdBytes.lean) encode words as fields of a natural number. A checked rule explains how reads change after a write, including when the write depends on earlier reads.
- [Tree induction](Checked/Margin/Law.txt) proves ordering, membership and the absence of an out-of-range key together. The timed theorem applies the resulting lemma to 300 insertions.
- [Carry propagation](Checked/Margin/Circuit.lean) supplies the adder rules.

This prototype accepts trusted, self-contained sources in a limited syntax. Check the output against the original statement, especially on new inputs. CRC-32 and SHA-256 check specific messages. The three modular identities alone do not prove primality. The seven benchmarks establish no speed guarantee for other Lean programs or AI proof search.

### Repeat the full experiment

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
