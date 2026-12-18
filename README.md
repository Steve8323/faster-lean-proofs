# Faster Proofs in Lean 4

**The repaired launcher completed every build. 1 of 7 tasks beat 3× individually on the first clean project build.** The combined build took 2.248 s versus 11.318 s with direct Lean (5.03×). Both methods used the same installed launcher. The ratio of medians over ten pairs was 4.41×.

Compiling and linking the launcher took 4.672 s. Charging that cost in full to the first optimized build gives 1.43× versus stock Lean for the combined project, with 0 of 7 standalone builds above 3×. All theorems retained their original statements and axiom dependencies. There is no timing gate.

[Article](https://stevehou.com/work/faster-lean-proofs) · [All measurements](launcher.csv) · [Launcher](Checked/Launcher/Driver.lean) · [Compiler](Checked/Launcher/prepare.pl) · [Runner](Checked/Launcher/measure.py) · [Goals](Checked/DirectSeven.lean) · [Generated proofs](generated/launcher-optimized.lean) · [Raw records](Checked/results/launch/trial.json)

## First clean project builds

Each method starts from the same source inputs with an empty output directory. Direct means `by decide +kernel`. Optimized means the rule selected from the source structure, including all helper proofs. Both use the same new executable and import resolution. All times in the tables are milliseconds. Speedup is direct divided by optimized, using unrounded times. The first build is included in the medians.

| Task | Direct first | Optimized first | First | Direct median | Optimized median | Median ratio | Pairs above 3× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 5,027.98 | 644.53 | 7.801× | 5,218.80 | 628.50 | 8.304× | 10/10 |
| SHA-256 | 3,542.40 | 1,334.53 | 2.654× | 3,581.58 | 1,349.52 | 2.654× | 0/10 |
| Binary tree | 654.29 | 271.16 | 2.413× | 595.29 | 263.49 | 2.259× | 0/10 |
| 64-bit adder | 922.04 | 369.87 | 2.493× | 855.51 | 344.05 | 2.487× | 1/10 |
| Mersenne | 145.09 | 167.54 | 0.866× | 154.68 | 160.50 | 0.964× | 0/10 |
| GCD | 146.90 | 126.14 | 1.165× | 141.51 | 131.30 | 1.078× | 0/10 |
| Override | 95.27 | 92.84 | 1.026× | 100.24 | 91.84 | 1.091× | 0/10 |
| Combined | 11,317.96 | 2,247.97 | 5.035× | 9,844.59 | 2,233.03 | 4.409× | 10/10 |

CRC-32 cleared 3× every time, the adder once and the other five never. SHA-256 had reached 3.13× by ratio of medians in v0.4 on another worker. The new run did not reproduce that result. It used a separate worker, a different executable and a small change to simplification. The stock controls here isolate the launcher on identical source.

The combined row is one compilation, with one startup. The standalone builds each pay for startup. The tree measurement includes checking the general proof. Mersenne emits byte-identical Lean source in both methods. GCD uses the same proof procedure with more explicit numeral types. Both are useful controls for variation. The override proof uses reflexivity and only needs the prelude. The direct proof also needs the tactic parser.

## Cost on a machine with only Lean installed

The stock columns use the standard Lean 4.36.0 executable for both proof methods. The last two columns charge the **entire** observed 4.672 s launcher build to each first project separately, as if it alone needed the tool. Each total is the sum of the one measured tool build and that task's first optimized build. It is a cost calculation, not eight separately timed installations. The final ratio compares stock direct to that total. Standard toolchain installation, input staging, path discovery, creation of empty project directories, binary hashing and the independent audits are outside the project timer.

| Task | Stock direct | Stock optimized | Stock ratio | Tool + optimized | Including tool |
| --- | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 5,693.59 | 593.16 | 9.599× | 5,316.75 | 1.071× |
| SHA-256 | 4,052.47 | 1,532.09 | 2.645× | 6,006.75 | 0.675× |
| Binary tree | 549.95 | 265.37 | 2.072× | 4,943.38 | 0.111× |
| 64-bit adder | 817.85 | 349.02 | 2.343× | 5,042.09 | 0.162× |
| Mersenne | 158.39 | 152.92 | 1.036× | 4,839.76 | 0.033× |
| GCD | 133.11 | 143.89 | 0.925× | 4,798.36 | 0.028× |
| Override | 100.23 | 85.68 | 1.170× | 4,765.06 | 0.021× |
| Combined | 9,867.22 | 2,330.93 | 4.233× | 6,920.18 | 1.426× |

## What the launcher changes

In the table below the launcher ratio divides the median optimized time under stock Lean by the median optimized time under the custom launcher. This isolates the launcher from the proof rewrite. A ratio below one means the custom launcher took longer.

| Task | Stock direct median | Stock optimized median | Stock ratio | Launcher ratio | Definitions only | First 3× budget |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 5,172.63 | 599.61 | 8.627× | 0.954× | 205.57 | 1,675.99 |
| SHA-256 | 3,550.41 | 1,369.52 | 2.592× | 1.015× | 310.62 | 1,180.80 |
| Binary tree | 601.56 | 267.95 | 2.245× | 1.017× | 143.50 | 218.10 |
| 64-bit adder | 854.48 | 348.56 | 2.451× | 1.013× | 151.07 | 307.35 |
| Mersenne | 159.03 | 153.08 | 1.039× | 0.954× | 99.55 | 48.36 |
| GCD | 140.23 | 130.55 | 1.074× | 0.994× | 99.18 | 48.97 |
| Override | 104.98 | 91.22 | 1.151× | 0.993× | 68.27 | 31.76 |
| Combined | 9,826.67 | 2,258.28 | 4.351× | 1.011× | 494.41 | 3,772.65 |

An empty module took 53.49 ms using the custom launcher and 61.41 ms using stock Lean, by median. The definitions-only diagnostic prewrites the source and import paths and removes every helper and goal. It measures startup, optimized imports, the common definitions and writing a compiled module. The budget is one third of the first direct time under the custom launcher. These are diagnostic comparisons on one worker. Neither diagnostic is a universal lower bound.

## Reproducing and fixing the crashes

The [earlier launcher](Checked/Launcher/Retired.lean) used minimal initialization. Linking a native function does not run the initializers of its Lean module. Automatic `SizeOf` lemmas on new types can call the `grind` normalizer. The old launcher loaded the attribute handler alone. In the [diagnosis](Checked/results/launch/crash.json), the tree, SHA-256 and combined builds terminated with signal 11. Adding the normalizer import removed all three crashes. SHA-256 and the combined build then reported a missing `rwa` tactic. The repaired driver initializes those modules and their related native entry points, reads the public library paths and calls Lean's ordinary frontend with trust level zero. This does not establish compatibility with arbitrary tactics, extensions or Lean versions.

The [static check](Checked/Launcher/pilots/check_imports.py) follows explicit Lean imports and pairs literal external symbol names with their Lean implementations. On the 4.36.0 sources it reports two missing imports for the retired driver, the normalizer and the interactive debugger client. The new driver has no misses under this check. The test does not cover arbitrary dynamic registration or C++ symbols.

The [original diagnostic script](Checked/Launcher/diagnose.py) is archived for inspection. It deliberately exercises the old crashing executable and writes temporary drivers in its current directory. It is excluded from the normal verification and build commands. The new suite also checks an independent inductive type, a structure and a proof using `rwa`.

The [launcher pilot](Checked/results/launch/initial.json) tested both the repaired driver and a reduced driver. I kept the driver that can generate the standard size lemmas. The [proof pilot](Checked/results/launch/probes.json) compared alternate proof terms on another worker. More explicit adder terms were slower, direct reflexivity failed for GCD and Mersenne, and merging all three byte-loop passes was slower. Skipping a redundant simplifier pass on dependent arguments reduced the SHA-256 median from 1,299 to 1,202 ms over three runs of the generated Lean file. This pilot excluded source generation. The [pilot scripts](Checked/Launcher/pilots) are archived separately and the new compiler applies that last rule to lowered byte loops. Both launchers receive identical generated source for each proof method. Both methods receive the same source slicing and public import resolution. No speed measurement enters the compiler. The frontend handles trusted self-contained files in a restricted dialect with flat declarations and closed goals with literal inputs. It cannot establish equivalence for arbitrary programs. New workloads need independent validation against the original definitions.

## How the test ran

One x86-64 Linux worker ran the four methods serially with one CPU, 6 GiB of memory, one Lean thread and one import worker. Each task has ten groups of four builds. For each task, each launcher ran first in five groups. The two proof methods within each launcher ran first five times each. Task order rotates. The first result is the first observation for that task and method, with no warm-up discarded. The OS file cache was shared. The installer read the linked binary to hash it before its first use. A clean project does not imply a cold OS page cache or a freshly booted worker.

The timer includes launching the Perl source pass, reading the inputs, emitting the proof and setup file, launching Lean, importing modules, elaborating and kernel checking, and writing the module and IR before exit. Builds share no project artifacts, saved proof environments or resident prover. The [CSV](launcher.csv) includes 320 project builds, 80 definitions-only builds, 20 empty modules and the tool compilation. The worker reported the processor as unknown.

Stock `leanchecker` replayed the first build of each task under each of the four conditions. I compared the compiled theorem types and axiom lists with the original Lean statements. The optimized combined proof also compiled against the full original definitions. Controls include renamed operations, changed inputs, independent arithmetic and false claims. Stock replay checks new declarations using installed imports. Both launchers reject the false override and the independent false equality. CRC-32, SHA-256 and the adder retain `propext`, `Classical.choice` and `Quot.sound`. The other four use no axioms.

## Reproduce

With Python 3.10 or later and Perl installed, run `python3 -B verify.py` at the root. This verifies hashes, regenerates source and setup data and checks the saved records offline. To exercise twelve negative checks against copies of the released data, run `python3 -B Checked/Launcher/pilots/test_records.py`. To perform fresh Lean checks, use the official Linux x86-64 Lean 4.36.0 distribution with its static libraries, `leanc` and `leanchecker`. The release worker used Perl v5.36.0 and Python 3.12.10. Use fresh output paths.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 -B Launcher/pilots/check_imports.py "$(lean --print-prefix)"
python3 -B Launcher/install.py .launcher
sh Launcher/build.sh direct-build direct .launcher
sh Launcher/build.sh optimized-build cold .launcher
python3 -B Margin/audit.py direct-build optimized-build
cmp direct-build/audit.json optimized-build/audit.json
```

For just the proof rewrites under the stock launcher, skip the installation and pass `"$(lean --print-prefix)"` in place of `.launcher` in both build commands. The measurement script creates its own temporary installation of the launcher so it can time the link.

```sh
python3 -B Launcher/measure.py new-launcher.json --pairs 10
python3 -B Launcher/audit_release.py new-launcher.json
```

[Previous v0.4.0 measurements](https://github.com/Steve8323/faster-lean-proofs/tree/v0.4.0) · [v0.3.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.3.0) · [v0.2.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.2.0)

## License

[MIT](LICENSE) · Steven Hou
