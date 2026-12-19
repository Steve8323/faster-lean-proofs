# Faster Proofs in Lean 4

**4.56× faster on the first clean combined build with stock Lean 4.36.0.** Rewriting the proofs cut elapsed time from **11.841 s to 2.596 s**, including setup, with zero additional axioms. The ratio of median times over ten builds per method was **4.51×**.

**One of seven** cleared 3× on its first standalone build. CRC-32 reached **8.46×** and SHA-256 reached **2.69×**. All seven improved on first use. Across ten pairs per task the rewrites won 69 of 70 standalone comparisons. Override took 0.438 ms longer in pair 9.

[Article](https://stevehou.com/work/faster-lean-proofs#results) · [Timings](dawn.csv) · [Source generator](Checked/Dawn/emit.pl) · [Original statements](Checked/DirectSeven.lean) · [Generated proof](generated/rapid-optimized.lean) · [Raw records](Checked/results/dawn/study.json)

## First clean builds on stock Lean

Direct Lean checks `by decide +kernel`. Both methods use the same single-launch startup. The timer starts before the shell command and ends after it exits. It covers locating the installed compiler, creating a project directory, reading the inputs, writing the source and setup, Lean startup, imports, elaboration, kernel checking all helper proofs and goals, and writing the compiled files. Combined is one separate build of all seven proofs.

Times are milliseconds. Speedup divides unrounded direct time by rewritten time. The last columns count pairs out of ten.

| Task | Direct first | Rewritten first | First speedup | Direct median | Rewritten median | Median ratio | Faster | Above 3× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 5,829.96 | 689.36 | 8.46× | 5,414.27 | 628.20 | 8.62× | 10/10 | 10/10 |
| SHA-256 | 3,455.95 | 1,282.36 | 2.69× | 3,532.56 | 1,356.00 | 2.61× | 10/10 | 0/10 |
| Binary tree | 738.09 | 319.43 | 2.31× | 584.89 | 297.69 | 1.96× | 10/10 | 0/10 |
| 64-bit adder | 932.78 | 376.99 | 2.47× | 755.76 | 350.80 | 2.15× | 10/10 | 0/10 |
| Mersenne | 194.69 | 164.75 | 1.18× | 182.21 | 152.19 | 1.20× | 10/10 | 0/10 |
| GCD | 169.43 | 140.37 | 1.21× | 165.96 | 136.56 | 1.22× | 10/10 | 0/10 |
| Override | 110.11 | 105.35 | 1.05× | 119.45 | 106.85 | 1.12× | 9/10 | 0/10 |
| Combined | 11,841.43 | 2,595.69 | 4.56× | 10,430.19 | 2,311.81 | 4.51× | 10/10 | 10/10 |

## What changed at startup

On this worker, the old shell command ran `lean --print-prefix` to locate the installation, then started Lean again to check the project. The new [build command](Checked/Dawn/build.sh) finds the distribution from the executable path. [The wrapper](Checked/Dawn/pipeline.pl) starts Lean once, generates the source while Lean initializes and sends those same bytes through standard input. It writes the source and setup files, waits for Lean and checks that the module and IR files exist. On Override, median time with the same rewritten proof fell from 179.4 to 106.8 ms.

With identical rewritten proofs, the new command finished sooner on the first build of every task. The first combined build fell from 2.800 s to 2.596 s. With direct proofs, the first SHA-256, adder and combined builds took longer. The combined direct time rose from 10.604 s to 11.841 s on first use and from 10.271 s to 10.430 s by median.

The new command leaves Lean’s internal initialization unchanged. This table compares both build commands on the same machine. Old columns include the earlier prefix query. The new command also changes input and setup handling and overlaps generation with startup. Times are medians in milliseconds. The last three columns compare the **same rewritten proofs** before and after the change. Negative savings mean a longer build.

| Task | Direct old | Direct new | Rewritten old | Rewritten new | Saved (ms) | Old / new | Faster |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 5,559.38 | 5,414.27 | 696.05 | 628.20 | 67.84 | 1.11× | 10/10 |
| SHA-256 | 3,587.56 | 3,532.56 | 1,443.52 | 1,356.00 | 87.52 | 1.06× | 8/10 |
| Binary tree | 653.11 | 584.89 | 349.10 | 297.69 | 51.41 | 1.17× | 10/10 |
| 64-bit adder | 849.81 | 755.76 | 415.19 | 350.80 | 64.39 | 1.18× | 10/10 |
| Mersenne | 243.83 | 182.21 | 216.53 | 152.19 | 64.34 | 1.42× | 10/10 |
| GCD | 217.97 | 165.96 | 192.93 | 136.56 | 56.37 | 1.41× | 10/10 |
| Override | 189.52 | 119.45 | 179.41 | 106.85 | 72.56 | 1.68× | 10/10 |
| Combined | 10,271.42 | 10,430.19 | 2,367.35 | 2,311.81 | 55.54 | 1.02× | 7/10 |

The fastest of 20 empty-module builds on this machine took **56.2 ms**. To beat 3×, Override needed to finish in under 36.7 ms. The fastest empty build missed that mark by 19.5 ms and came within 0.28 ms of the GCD budget. The median was 61.3 ms reading a file and 60.1 ms reading standard input. These separate diagnostics use prewritten inputs and include writing the output module. They describe this worker and do not establish a universal limit.

For Override the first-build gap was 4.76 ms. If a future startup change saved the same amount on both sides and left that gap unchanged, it would have to remove more than 102.97 ms from each build to reach a speedup above 3×.

In a [separate pilot](Checked/results/dawn/pilot.json), the median time to print Lean's version was 39.1 ms and the median empty build took 42.7 ms. Lean's own profiler attributed 29.1 ms to initialization in one empty build. Main-thread execution, allocator settings, eager symbol binding and RAM-backed project storage failed to beat the default empty-build median in that pilot. A smaller [prelude-only proof](Checked/Dawn/term.lean) for Mersenne took 97.1 ms versus 84.2 ms for the existing proof, so the release keeps the existing source. An earlier `-j0` test failed with an internal task manager error. The 320 builds in the main study use `-j1`. The pilot’s separate proof timings start after locating Lean and creating the directory. In those shorter tests the adder took 226.6 ms with overlapping startup versus 222.4 ms without it.

[v0.7.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.7.0) measured 5.23× on another machine with the timer starting after toolchain lookup and directory creation. The new timing includes both steps. The generated Lean source matches v0.7.0 byte for byte for all tasks and methods. The [optional custom launcher](https://github.com/Steve8323/faster-lean-proofs/tree/v0.6.1#optional-custom-launcher) remains a historical comparison. The current study only uses the unmodified stock executable.

## Build with stock Lean

Install stock Lean 4.36.0 with `leanchecker`, Perl and Python 3.10 or newer. Use the official distribution's `bin` directory on PATH or an elan installation with the pinned toolchain. Start at the repository root with fresh output directories.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sh Dawn/build.sh direct-build direct
sh Dawn/build.sh optimized-build optimized
python3 -B Margin/audit.py direct-build optimized-build
cmp direct-build/audit.json optimized-build/audit.json
```

To time the previous startup method for comparison, use `serialDirect` or `serialOptimized` in place of the last argument, each with a new output directory. To build another input, append the absolute path of the goals file followed by one or more absolute paths to definition files.

With the standard elan shim, the command uses `elan which lean`. For other layouts it can fall back to `lean --print-prefix`. The measured worker used the distribution on PATH.

To check records without running Lean, run `python3 -B verify.py` from the repository root. It checks file hashes, regenerates sources and verifies saved audits, timing records and CSV files. Run `python3 -B Checked/Dawn/test_records.py` for 28 negative tests on copies of the records. On Unix, `python3 -B Checked/Dawn/test_discovery.py` uses a deliberately failing shell stub to test toolchain lookup, input delivery and error handling without Lean.

## Trust and scope

The generator selects proof rules by program structure. There is no performance gate, precomputed proof environment or running Lean service. The [previous release](https://github.com/Steve8323/faster-lean-proofs/tree/v0.7.0#what-changed) describes the rules, including the general tree invariant, prefix adder and decreasing recursion. The prototype expects trusted, self-contained inputs and covers a limited set of declaration shapes and closed goals. Results cover building these proofs and exclude human or AI search time.

Stock `leanchecker` replayed the first module for all eight workloads and all four methods. The compiled theorem types and axiom lists matched each other and the earlier records. CRC-32, SHA-256 and the adder use `propext`, `Classical.choice` and `Quot.sound`. The other four use no axioms. Changed inputs and renamed functions compiled under both single-launch methods. Both rejected a false claim involving an executable override. The earlier original-definition and [counterexample checks](Checked/Rapid/crosscheck.py) remain in the archive.

## Reproduce the benchmark

From `Checked`, use the official Linux x86-64 distribution including library sources. The recorded run used Python 3.12.10 and Perl v5.36.0.

```sh
python3 -B Dawn/study.py new-dawn.json --pairs 10
python3 -B Dawn/verify_study.py new-dawn.json
python3 -B Dawn/pilot.py new-pilot.json
python3 -B Dawn/verify_pilot.py new-pilot.json
```

One Linux worker with two CPUs and 6 GiB of memory ran 320 clean project builds serially. Source generation and Lean initialization can overlap within one build. Each Lean process used one Lean thread and one import worker. For every task, each startup method ran first five times and each proof method ran first five times within each startup method. The first observation counts. The OS file cache could be shared. Toolchain installation, benchmark harness checks, staging shared inputs, audits and controls were outside the clock. The [CSV](dawn.csv) includes the 320 builds and 20 empty-module diagnostics. Use wall time for speedups. The CPU counters are coarse.

## License

[MIT](LICENSE) · Steven Hou
