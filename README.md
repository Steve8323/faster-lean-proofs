# Faster Proofs in Lean 4

**5.23× faster on the first clean combined build with stock Lean 4.36.0.** The same seven statements took **16.643 s directly and 3.183 s with rewrites**, with zero additional axioms. The ratio of median times across ten builds per method was **5.61×**.

**Two of seven** exceeded 3× on the first standalone build. CRC-32 reached **9.20×** and SHA-256 reached **3.49×**. All seven first builds improved. The rewrites won 69 of 70 standalone comparisons. Only Override had a slower run.

[Article](https://stevehou.com/work/faster-lean-proofs#results) · [Timings](rapid.csv) · [Compiler](Checked/Rapid/prepare.pl) · [Original statements](Checked/DirectSeven.lean) · [Generated proof](generated/rapid-optimized.lean) · [Raw records](Checked/results/rapid/confirm.json)

## First clean builds on stock Lean

Times are in milliseconds. Direct uses `by decide +kernel`. The clock includes the source pass, setup, Lean startup, imports, elaboration, kernel checking of every helper and goal, writing the compiled module and process exit. Each ratio divides unrounded direct time by rewritten time. The last two columns count paired results out of ten. Combined shares startup and imports once.

| Task | Direct first | Rewritten first | First speedup | Direct median | Rewritten median | Median ratio | Faster | Above 3× |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 8,080.44 | 878.61 | 9.20× | 9,263.71 | 885.73 | 10.46× | 10/10 | 10/10 |
| SHA-256 | 7,032.60 | 2,012.39 | 3.49× | 6,372.20 | 2,057.10 | 3.10× | 10/10 | 5/10 |
| Binary tree | 891.46 | 329.55 | 2.71× | 1,057.56 | 356.73 | 2.96× | 10/10 | 2/10 |
| 64-bit adder | 1,285.94 | 574.08 | 2.24× | 1,282.67 | 448.37 | 2.86× | 10/10 | 3/10 |
| Mersenne | 193.74 | 165.19 | 1.17× | 212.24 | 174.59 | 1.22× | 10/10 | 0/10 |
| GCD | 170.79 | 132.43 | 1.29× | 173.37 | 146.15 | 1.19× | 10/10 | 0/10 |
| Override | 115.23 | 100.59 | 1.15× | 120.34 | 107.67 | 1.12× | 9/10 | 0/10 |
| Combined | 16,642.93 | 3,183.01 | 5.23× | 18,168.43 | 3,237.37 | 5.61× | 10/10 | 10/10 |

## Where the time goes

To exceed 3× on Override, the entire build must finish in under 38.4 ms. On this machine the fastest of ten empty modules took **72.4 ms** and the median was **73.9 ms**. Even the fastest missed the budgets for all three short tasks. For Mersenne, GCD and Override, compiling the optimized imports and definitions without any goals or proof helpers already exceeded the time available. These diagnostics describe this run. They do not establish a universal lower bound.

The budget is one third of each first direct time. Definitions are median wall times for separate runs with source and paths prepared. The two version columns show **full median build times on this same worker**. The ratio divides the previous median by the new median. A ratio below 1 means the new version took longer. All times are milliseconds.

| Task | 3× budget | Definitions | v0.6.1 | v0.7.0 | Median ratio | Faster than v0.6.1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CRC-32 | 2,693.48 | 243.96 | 885.23 | 885.73 | 0.999× | 5/10 |
| SHA-256 | 2,344.20 | 385.30 | 2,221.09 | 2,057.10 | 1.080× | 7/10 |
| Binary tree | 297.15 | 193.41 | 377.77 | 356.73 | 1.059× | 8/10 |
| 64-bit adder | 428.65 | 185.63 | 467.30 | 448.37 | 1.042× | 8/10 |
| Mersenne | 64.58 | 112.24 | 175.42 | 174.59 | 1.005× | 5/10 |
| GCD | 56.93 | 108.61 | 150.56 | 146.15 | 1.030× | 10/10 |
| Override | 38.41 | 83.16 | 109.86 | 107.67 | 1.020× | 5/10 |
| Combined | 5,547.64 | 645.15 | 4,014.26 | 3,237.37 | 1.240× | 8/10 |

On this worker the first adder build took 574.1 ms with the new rules, up from 431.7 ms with the previous rules. The combined median went from 4.014 s to 3.237 s. The CRC-32 medians were within 1 ms of each other.

## What changed

- The [tree proof](Checked/Rapid/Tree.txt) passes ordering bounds through the branches of the tree. It proves the general result for every insertion count before applying it to 300 insertions.
- The [adder proof](Checked/Rapid/Prefix.pl) derives the number of doubling steps from the word width. It shares a carry identity between the initial step and the final sum and proves the test loop succeeds for every iteration count.
- The [recursion pass](Checked/Rapid/Fix.pl) translates two-argument natural-number recursions with a modular decrease to Lean's own `WellFounded.Nat.fix`. It retains the decrease proof. The earlier [natural-number pass](Checked/Scalar/Nat.pl) still handles predecessor recursion.
- The [source pass](Checked/Rapid/prepare.pl) loads rules only for relevant syntax, narrows imports and reduces repeated simplification in word and byte loops. It never times alternative proofs or selects a method by past performance.

The prototype handles trusted, self-contained inputs with a limited set of declaration shapes and closed goals. It can fail on unsupported syntax. The timing results cover these inputs only. They exclude proof search by humans or AI.

## Trust and controls

Stock `leanchecker` replayed the first module of each task for each of the three methods. The compiled theorem types and axiom lists matched. CRC-32, SHA-256 and the adder retain exactly `propext`, `Classical.choice` and `Quot.sound`. The other four use no axioms. The rewritten proofs also checked against the full original definitions in a separate build.

The [control cases](Checked/Rapid/bench.py) include changed inputs, renamed functions and a false conclusion for a function whose executable implementation disagrees with its definition. Lean rejected the false conclusion under both proof methods. [Two additional checks](Checked/Rapid/open_checks.py) proved the new recursion translation equal to the original for all inputs, including a changed state update. Lean rejected both versions with swapped initial arguments. The [extra checks](Checked/Rapid/crosscheck.py) cover 8-, 13- and 32-bit adders and a different tree generator. Both methods rejected an incorrect carry shift. A separate kernel proof shows that the broken adder gives 4 for 1 + 1 and fails the loop test. The tests establish these cases. A general correctness proof for the source pass remains open.

## Build with stock Lean

Use stock Lean 4.36.0 with `leanchecker`, Perl and Python 3.10 or newer. From the repository root, use fresh output directories.

```sh
cd Checked
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export PATH="$(lean --print-prefix)/bin:$PATH"
sh Rapid/build.sh direct-build direct
sh Rapid/build.sh optimized-build optimized
python3 -B Margin/audit.py direct-build optimized-build
cmp direct-build/audit.json optimized-build/audit.json
```

For an offline check from the repository root, run `python3 -B verify.py`. It verifies the file manifest, regenerates the sources and setup information and checks saved audits and timings. Run `python3 -B Checked/Rapid/test_records.py` for 24 negative tests on copies of the records. Neither command invokes Lean.

## Reproduce the benchmark

From `Checked` with the PATH above, use the official Linux x86-64 Lean 4.36.0 distribution including library sources. The release used Python 3.13.18 and Perl v5.38.2.

```sh
python3 -B Rapid/bench.py new-rapid.json --pairs 10
python3 -B Rapid/verify_rapid.py new-rapid.json
python3 -B Rapid/crosscheck.py new-cases.json --run
```

The [benchmark](Checked/Rapid/bench.py) ran serially on a Google Colab Linux CPU (Intel Xeon at 2.20 GHz) with one Lean thread and one import worker. Each of eight workloads ran ten times per method. The direct and rewritten builds ran next to each other, each first five times. The previous rewrites ran before or after that pair five times each. Task order rotated. The direct and previous Lean sources match v0.6.1 byte for byte. Their setup data also match after normalizing the toolchain path.

The first observation counts. Each build used a fresh process and an empty project directory. The operating system could cache files. Toolchain installation and discovery, staging common inputs, creating directories and independent audits were outside the timer. The [CSV](rapid.csv) includes all 240 builds and the 90 separate diagnostics. An [exploratory startup test](Checked/results/rapid/probe.json) on another CPU used [prewritten files](Checked/Rapid/probe.py) and is excluded from those results.

## Optional custom launcher

The [earlier release](https://github.com/Steve8323/faster-lean-proofs/tree/v0.6.1) measured 4.42× on stock Lean and 4.28× with the optional custom launcher installed. Charging its 4.129 s build cost reduced the latter to 1.43× against direct stock Lean. That study used a different machine. Use the comparison above to assess the new proof rules on the same machine.

[Earlier measurements and launcher instructions](https://github.com/Steve8323/faster-lean-proofs/tree/v0.6.1#optional-custom-launcher) · [Four-way measurements](scalar.csv) · [Short-task repeatability](repeatability.csv)

## License

[MIT](LICENSE) · Steven Hou
