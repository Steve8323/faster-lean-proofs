# Faster Proofs in Lean 4

**All seven standalone proofs finished sooner on the first clean project build with both launchers.** Mersenne went from 159.7 ms to 131.4 ms (1.22×) with the custom launcher installed. The combined build took 2.135 s versus 9.142 s (4.28×). CRC-32 alone cleared 3× individually.

Over ten repetitions, the optimized project was faster in 69/70 standalone pairs with the installed launcher and 68/70 on stock Lean. The compiler does not consult timing data. Every theorem kept its statement and axiom dependencies.

Stock Lean with just the proof rewrites measured 4.42× on the first combined build. Compiling and linking the optional launcher took 4.129 s. Charging all of it to the first project gives 1.43× versus stock direct on the combined build and 0/7 standalone results above 3×.

[Article](https://stevehou.com/work/faster-lean-proofs) · [Measurements](scalar.csv) · [Compiler](Checked/Scalar/prepare.pl) · [Arithmetic pass](Checked/Scalar/Nat.pl) · [Runner](Checked/Scalar/study.py) · [Original statements](Checked/DirectSeven.lean) · [Generated source](generated/scalar-optimized.lean) · [Raw records](Checked/results/scalar/trial.json)

## First clean project builds

Both methods use the same installed launcher. Direct uses `by decide +kernel`. The optimized build includes every generated helper proof. Times are milliseconds. Speedup divides direct by optimized, using unrounded times. The median columns use the ten measurements from each method, including the first.

| Task | Direct first | Optimized first | First | Direct median | Optimized median | Median ratio | Pairs above 3× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 5,074.71 | 585.46 | 8.668× | 4,945.58 | 586.63 | 8.431× | 10/10 |
| SHA-256 | 3,509.31 | 1,339.70 | 2.619× | 3,440.74 | 1,344.81 | 2.559× | 0/10 |
| Binary tree | 502.95 | 255.47 | 1.969× | 542.37 | 272.76 | 1.988× | 0/10 |
| 64-bit adder | 684.90 | 347.84 | 1.969× | 710.80 | 345.89 | 2.055× | 0/10 |
| Mersenne | 159.69 | 131.41 | 1.215× | 160.40 | 134.99 | 1.188× | 0/10 |
| GCD | 132.08 | 123.44 | 1.070× | 145.89 | 128.64 | 1.134× | 0/10 |
| Override | 101.61 | 87.11 | 1.166× | 103.39 | 92.97 | 1.112× | 0/10 |
| Combined | 9,141.68 | 2,134.87 | 4.282× | 9,102.31 | 2,183.01 | 4.170× | 10/10 |

The combined row is one build that pays for startup and imports once. The tree time includes proving the general result and using it for 300 insertions. The override keeps its executable replacement. The kernel checks the original logical definition.

## Did any individual build take longer?

Wins count pairs where the optimized build took less time. The low and high columns give the full range of pairwise ratios. Values below 1× indicate a slowdown. All pairs count. Timing one clean project with a shared OS file cache cannot guarantee a win on every run or machine.

| Task | Installed wins | Low | High | Stock wins | Low | High |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 10/10 | 7.146× | 8.888× | 10/10 | 7.718× | 8.625× |
| SHA-256 | 10/10 | 2.381× | 2.683× | 10/10 | 2.414× | 2.564× |
| Binary tree | 10/10 | 1.845× | 2.147× | 10/10 | 1.766× | 2.180× |
| 64-bit adder | 10/10 | 1.936× | 2.167× | 10/10 | 1.983× | 2.199× |
| Mersenne | 9/10 | 0.993× | 1.258× | 10/10 | 1.080× | 1.548× |
| GCD | 10/10 | 1.048× | 1.315× | 10/10 | 1.076× | 1.346× |
| Override | 10/10 | 1.062× | 1.252× | 8/10 | 0.849× | 1.182× |
| Combined | 10/10 | 4.003× | 4.282× | 10/10 | 4.082× | 4.421× |

## Independent repeatability check

A second worker ran [432 additional clean builds](repeatability.csv) on the three shortest tasks. For each launcher and task, 24 groups contain a direct build, an optimized build and a second identical direct build. Each of the six possible orders appears four times. Only the designated direct build is the comparator. The last column compares the two direct runs, measuring the spread possible without changing the code.

| Task | Lean | Wall ratio | CPU ratio | Wall wins | CPU wins | Identical direct runs |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Mersenne | custom | 1.184× | 1.273× | 24/24 | 24/24 | 0.789× to 1.136× |
| Mersenne | stock | 1.186× | 1.154× | 24/24 | 22/24 | 0.944× to 1.138× |
| GCD | custom | 1.131× | 1.091× | 21/24 | 19/24 | 0.882× to 1.234× |
| GCD | stock | 1.094× | 1.087× | 20/24 | 16/24 | 0.755× to 1.225× |
| Override | custom | 1.171× | 1.143× | 20/24 | 16/24 | 0.742× to 1.349× |
| Override | stock | 1.233× | 1.111× | 22/24 | 16/24 | 0.671× to 1.341× |

Across these tasks, 131/144 optimized builds won on elapsed time and 113/144 used less child CPU time. Wall and CPU ratios divide medians. The wall clock includes process launch and exit. The CPU clock adds user and system time for the child process. The worker accounted for CPU time in 10 ms increments. There were 19 CPU ties. Of the 13 slower wall-clock results, eight used more recorded CPU time, four tied and one used less. The worker reported zero context switches in every sample. These counters are too coarse to attribute individual losses to scheduling. The repeated direct builds show substantial variation even on identical source. These observations are separate from the original ten groups.

## Arithmetic lowering

In [v0.5](https://github.com/Steve8323/faster-lean-proofs/tree/v0.5.0), both Mersenne paths produced identical Lean source and the first pair measured 0.87×. The new compiler writes simple recursive natural-number functions using Lean's own `Nat.brecOn` and `Nat.casesOn`. It emits explicit natural-number operations and literals, keeping the original equality instance. This removes pattern compilation and some type inference. The rule recognizes a zero case and successor calls on the predecessor, with a variable number of natural-number arguments. It has no benchmark names, fixed answers or timing threshold.

For well-founded natural-number recursion with a direct modular decrease proof, Lean receives that proof before the usual goal simplification. The version-specific option `debug.rawDecreasingByGoal` leaves the termination obligation and kernel checks in force. The source pass skips the import map for narrow headers on both sides. The direct Lean sources for all eight builds match the previous release. The two experiments ran on different workers. The within-run comparisons above control for that difference.

The [equivalence checks](Checked/Scalar/bridges.py) use Lean to compare the recursive functions on all inputs. The two Mersenne wrapper checks each quantify over the operation they call. A separate summation function exercises the translation with different arguments and a different update. Lean rejects replacing multiplication with addition and rejects the wrong sum under either proof method. These checks cover the particular sources tested. There is no proof of compiler correctness for arbitrary programs.

[Earlier attempts](Checked/Scalar/pilots/README.md) include the failed comparisons and prewritten-file timings. The compiler supports trusted, self-contained inputs with flat declarations, ordinary built-in operators and closed goals with literal arguments. It is not a replacement for the full Lean frontend. The custom launcher is optional and unchanged from v0.5.

## Cost on a machine with only Lean installed

The stock columns use the standard Lean 4.36.0 executable for both proof methods. The last two columns charge the **entire** observed 4.129 s launcher build to each first project separately, as if it alone needed the tool. Each total adds the one measured tool build to that task's first optimized build. The tool was built once. The final ratio compares stock direct to that total. Standard toolchain installation, input staging, path discovery, creation of empty project directories, binary hashing and the independent audits are outside the project timer.

| Task | Stock direct | Stock optimized | Stock ratio | Tool + optimized | Including tool |
| --- | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 4,751.44 | 569.61 | 8.342× | 4,714.91 | 1.008× |
| SHA-256 | 3,255.50 | 1,345.29 | 2.420× | 5,469.14 | 0.595× |
| Binary tree | 514.38 | 260.65 | 1.973× | 4,384.91 | 0.117× |
| 64-bit adder | 666.31 | 324.90 | 2.051× | 4,477.28 | 0.149× |
| Mersenne | 155.16 | 127.90 | 1.213× | 4,260.86 | 0.036× |
| GCD | 134.21 | 113.33 | 1.184× | 4,252.88 | 0.032× |
| Override | 107.37 | 90.85 | 1.182× | 4,216.55 | 0.025× |
| Combined | 8,987.68 | 2,032.96 | 4.421× | 6,264.31 | 1.435× |

## What the launcher changes

In the table below the launcher ratio divides the median optimized time under stock Lean by the median optimized time under the custom launcher. This isolates the launcher from the proof rewrite. A ratio below one means the custom launcher took longer.

| Task | Stock direct median | Stock optimized median | Stock ratio | Launcher ratio | Definitions only | First 3× budget |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 4,691.30 | 590.63 | 7.943× | 1.007× | 203.14 | 1,691.57 |
| SHA-256 | 3,256.96 | 1,320.60 | 2.466× | 0.982× | 288.59 | 1,169.77 |
| Binary tree | 534.75 | 270.96 | 1.974× | 0.993× | 147.87 | 167.65 |
| 64-bit adder | 711.71 | 333.61 | 2.133× | 0.964× | 151.23 | 228.30 |
| Mersenne | 161.70 | 132.39 | 1.221× | 0.981× | 91.69 | 53.23 |
| GCD | 145.57 | 128.91 | 1.129× | 1.002× | 98.43 | 44.03 |
| Override | 103.74 | 95.34 | 1.088× | 1.025× | 71.73 | 33.87 |
| Combined | 9,034.15 | 2,166.66 | 4.170× | 0.993× | 479.86 | 3,047.23 |

An empty module took 61.06 ms using the custom launcher and 59.79 ms using stock Lean, by median. The definitions-only diagnostic prewrites the source and import paths and removes every helper and goal. It measures startup, optimized imports, the optimized definitions and writing a compiled module. The budget is one third of the first direct time under the custom launcher. These are diagnostic comparisons on one worker. Neither diagnostic is a universal lower bound.

## How the test ran

One x86-64 Linux worker ran the four methods serially with one CPU, 6 GiB of memory, one Lean thread and one import worker. Each task has ten groups of four builds. For each task, each launcher ran first in five groups. The two proof methods within each launcher ran first five times each. Task order rotates. The first result is the first observation for that task and method, with no warm-up discarded. The OS file cache was shared. The installer read the linked binary to hash it before its first use. A clean project does not imply a cold OS page cache or a freshly booted worker.

The timer includes launching the Perl source pass, reading the inputs, emitting the proof and any setup file, launching Lean, importing modules, elaborating and kernel checking, and writing the module and IR before exit. Builds share no project artifacts, saved proof environments or resident prover. The [CSV](scalar.csv) includes 320 project builds, 80 definitions-only builds, 20 empty modules and the tool compilation. The worker reported the processor as unknown.

Stock `leanchecker` replayed the first build of each task under each of the four conditions. I compared the compiled theorem types and axiom lists with the original Lean statements. The optimized combined proof also compiled against the full original definitions. Controls include renamed operations, changed inputs, independent arithmetic and false claims. Stock replay checks new declarations using installed imports. Both launchers reject the false override and the independent false equality. CRC-32, SHA-256 and the adder retain `propext`, `Classical.choice` and `Quot.sound`. The other four use no axioms.

## Reproduce

With Python 3.10 or later and Perl installed, run `python3 -B verify.py` at the root. This verifies hashes, regenerates source and setup data and checks the saved records offline. To exercise fifteen negative checks against copies of the released data, run `python3 -B Checked/Scalar/test_records.py`. To perform fresh Lean checks, use the official Linux x86-64 Lean 4.36.0 distribution with its static libraries, `leanc` and `leanchecker`. The release worker used Perl v5.36.0 and Python 3.12.10. Use fresh output paths.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export PATH="$(lean --print-prefix)/bin:$PATH"
sh Scalar/build.sh direct-build direct "$(lean --print-prefix)"
sh Scalar/build.sh optimized-build cold "$(lean --print-prefix)"
python3 -B Margin/audit.py direct-build optimized-build
cmp direct-build/audit.json optimized-build/audit.json
```

To reproduce the four-way benchmark, run the following commands from the same directory. The runner installs and times its own temporary launcher and repeats all stock checks. To use that launcher separately run `python3 -B Launcher/install.py .launcher` and pass `.launcher` to both build commands as the third argument.

```sh
python3 -B Scalar/study.py new-scalar.json --pairs 10
python3 -B Scalar/audit_release.py new-scalar.json
python3 -B Scalar/variation.py new-repeat.json
python3 -B Scalar/variation.py new-repeat.json new-scalar.json
```

[Previous v0.5.0 measurements](https://github.com/Steve8323/faster-lean-proofs/tree/v0.5.0) · [v0.4.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.4.0) · [v0.3.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.3.0) · [v0.2.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.2.0)

## License

[MIT](LICENSE) · Steven Hou
