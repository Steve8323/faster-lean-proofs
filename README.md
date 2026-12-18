# Faster Proofs in Lean 4

**The combined clean build measured 4.44× faster than direct Lean, including setup.** 2 of 7 standalone medians cleared 3×. All seven theorem statements and axiom dependencies matched full-source Lean 4.36.0. Both methods use the new startup code. There is no timing gate.

Compared with v0.3 on the same worker, v0.4 took less time on 7 of 7 standalone tasks by median. Lean took 150.08 ms to build the combined import header by default and 130.14 ms with the new library path list. That diagnostic excludes source generation and proofs.

[Article](https://stevehou.com/work/faster-lean-proofs) · [All timings](start.csv) · [Runner](Checked/Start/benchmark.py) · [Compiler](Checked/Start/prepare.pl) · [Goals](Checked/DirectSeven.lean) · [Generated proof](generated/start-cold.lean) · [Records](Checked/results/start/study.json)

## Clean builds

Each row reports median elapsed milliseconds over ten builds per method. Speedup divides the direct median by the optimized median. Wins count pairs where the optimized version finished first by elapsed time. The last column divides the median optimized time for v0.3 by the corresponding time for v0.4. A ratio below one means the new method took longer.

| Task | Direct | Optimized | Speedup | Wins | v0.3 optimized | v0.3 / v0.4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 4,023.82 | 437.04 | 9.207× | 10/10 | 473.79 | 1.084× |
| SHA-256 | 2,985.99 | 954.82 | 3.127× | 10/10 | 1,084.44 | 1.136× |
| Binary tree | 407.46 | 203.30 | 2.004× | 10/10 | 245.33 | 1.207× |
| 64-bit adder | 586.84 | 256.90 | 2.284× | 10/10 | 360.78 | 1.404× |
| Mersenne | 121.52 | 122.48 | 0.992× | 6/10 | 152.19 | 1.243× |
| GCD | 111.64 | 105.40 | 1.059× | 9/10 | 127.25 | 1.207× |
| Override | 82.93 | 73.73 | 1.125× | 10/10 | 98.64 | 1.338× |
| Combined | 7,022.13 | 1,582.95 | 4.436× | 10/10 | 1,660.83 | 1.049× |

On the first pair CRC-32 measured 10.05×, SHA-256 measured 2.76× and the combined build measured 4.72×. CRC-32 cleared 3× in all ten pairs. SHA-256 cleared it in six, so its 3× result is sensitive to variation. The combined build passed 3× in 10 of 10 pairs. The lowest ratio was 4.028×. It pays for startup and imports once. The Mersenne task produces identical Lean source in all three methods, so the direct comparison there measures timing noise. The two GCD proofs use the same procedure with different numeral annotations. The override keeps its executable replacement. A reflexivity proof needs only the prelude while direct Lean uses the tactic parser. Both methods rejected the wrong override.

## Lean startup

For a normal public import, Lean's default resolver opens files for server and private declarations in case they will be needed later. The [compiler](Checked/Start/prepare.pl) supplies Lean's standard `--setup` option with paths to the public data and compiler files, leaving `import all` to the normal resolver. A [list of module names](Checked/Start/modules.txt) comes from Lean's own distribution. It contains no elaborated environment, project data, generated proof, result or timings. [Regenerate it](Checked/Start/index.py) from the distribution sources. The runner checks it before starting. Both methods construct the paths from the current imports in every timed build.

The following diagnostic times stock Lean 4.36.0 compiling just each optimized header through module output, ten times per column. The first column uses v0.3 imports. Default and mapped use identical v0.4 imports. The map is already written for this diagnostic. Creating it is included in the main table above. A negative saving means the mapped version took longer.

| Task | Previous (ms) | Default (ms) | Mapped (ms) | Saved (ms) |
| --- | ---: | ---: | ---: | ---: |
| CRC-32 | 155.36 | 145.07 | 131.60 | +13.48 |
| SHA-256 | 144.57 | 140.99 | 128.30 | +12.68 |
| Binary tree | 70.39 | 67.41 | 69.37 | -1.96 |
| 64-bit adder | 126.68 | 100.17 | 91.33 | +8.84 |
| Mersenne | 60.02 | 59.89 | 60.68 | -0.78 |
| GCD | 68.85 | 65.34 | 67.17 | -1.83 |
| Override | 55.79 | 54.02 | 56.15 | -2.13 |
| Combined | 144.34 | 150.08 | 130.14 | +19.94 |

A bare module without imports or proofs took 52.83 ms at the median on this worker. For comparison, the whole optimized build would need to fit within 27.64 ms for the override, 37.21 ms for GCD and 40.51 ms for Mersenne to reach 3×. This diagnostic depends on the machine, toolchain and launch method.

## What changed

A Perl program now performs dependency slicing and proof generation. The tree law moves intermediate lemmas inside one proof. The adder proof connects the original function to a carry lemma at its declared width. The byte-loop rule combines array and counter simplifications and proves a reusable conversion for word rotations. I discarded an experimental launcher that failed to compile all the tasks. The release uses the official Lean executable.

One exploratory configuration removed `Init.Simproc` from unsigned-word inputs. This changed the direct proofs' axiom lists on CRC-32 and SHA-256. I stopped that comparison and restored the original imports for these inputs on both sides. The released runs retain identical axiom lists. The bit-vector-only import set omits that module.

## Method and limitations

A single Linux x86-64 worker with one CPU and 6 GiB of memory ran Lean with one thread and one import worker. Each timed build starts with four original input files, the requested goals, an installed toolchain and an empty output directory. Measurement begins before launching the source pass and ends when Lean exits with the proof source, .olean files and IR on disk. The time includes reading, slicing, generating the paths and helper proofs, Lean startup, imports, elaboration and kernel checking. It excludes software installation, staging inputs, creating the empty directory and independent audits. No resident prover, project artifacts or import snapshots are reused. The OS file cache was left alone.

The standalone order rotates. Within each task direct and optimized each go first five times relative to each other. The runner also executes the archived v0.3 optimized compiler before five pairs and after five pairs. Combined builds follow. The CSV contains all 240 project builds, 240 header measurements and 10 empty-module runs. The header tests run after the project builds. No measurements from the completed experiment were discarded.

The first module for each task and method went through `leanchecker`, compiled statement comparison and axiom checks. The combined proof also ran against the unpruned original definitions. Additional controls change the workloads, rename operations, check new inputs and reject both false override proofs. The same three standard axioms appear in CRC-32, SHA-256 and the adder. The other four use none.

This is a source transformer for trusted, self-contained Lean files. It handles a restricted dialect with flat declarations, explicit dependencies and closed queries with literal operands. It selects rules by syntax. It cannot guarantee name resolution or source equivalence on arbitrary Lean programs. Always check new applications against the original source. This is a benchmark of verification cost. It does not measure automated proof search.

## Reproduce this version

Use Python 3.10 or later and standard Perl 5.36 on Linux (the offline checks also run on macOS with Perl 5.34). From the repository root, `python3 -B verify.py` checks hashes and regenerates the proof sources, path lists and tables offline. The verifier checks recorded audits. To perform new Lean checks, install the official Linux Lean 4.36.0 release with `leanchecker` and run the following commands with fresh output paths.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sh Start/build.sh fresh-direct direct
sh Start/build.sh fresh-optimized cold
python3 -B Margin/audit.py fresh-direct fresh-optimized
cmp fresh-direct/audit.json fresh-optimized/audit.json
python3 -B Start/benchmark.py --pairs 10 new-start.json
python3 -B Start/verify.py new-start.json
```

[Previous v0.3.0 documentation and measurements](https://github.com/Steve8323/faster-lean-proofs/tree/v0.3.0) · [v0.2.0](https://github.com/Steve8323/faster-lean-proofs/tree/v0.2.0)

## License

[MIT](LICENSE) · Steven Hou
