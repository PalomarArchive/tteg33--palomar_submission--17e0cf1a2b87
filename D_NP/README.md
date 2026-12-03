# A fixed Diophantine verifier for native binary bitwise inclusion

Jingyang Yu · jingyang.yu@mail.utoronto.ca

This standalone Lean project prepares two statements from the D = NP manuscript for the Palomar Registry. It is based on the [original Lean 4.24 development](https://github.com/tteg33/math/tree/45c1975f3514bd14107de7bfe516efc7aa487922/complexity_theory/D_NP/lean/DiophantineNP). The manuscript and its bibliography are available [in the source repository](https://github.com/tteg33/math/tree/45c1975f3514bd14107de7bfe516efc7aa487922/complexity_theory/D_NP/lean/DiophantineNP/manuscript).

| Comparator declaration | Mathematical statement |
| --- | --- |
| `DiophantineNPRegistry.nativeVerifier` | One fixed integer polynomial represents bitwise inclusion of two nonnegative integers. For a true inclusion at width $n$, some root has total signed witness length at most $(n+2)^C$ for a fixed $C$. Every integer root certifies a true inclusion. |
| `DiophantineNPRegistry.classEquality` | For binary numerical languages, a fixed Diophantine equation with a polynomial total witness-bit cutoff and a deterministic polynomial-time verifier with polynomial-bit certificates define the same class. |

[Challenge.lean](Challenge.lean) gives the definitions, including the tape encoding and the time-bounded verifier, with two deliberate proof holes. [Solution.lean](Solution.lean) proves the corresponding declarations from the development in [DiophantineNP](DiophantineNP). The polynomial exponent in the first theorem is existential. The complexity corollary uses framed binary natural-number inputs and mathlib's deterministic TM2 model. The [formalization metadata](formalization.yaml) records sources, limits, prior review and AI assistance.

## Local build

Use the version in `lean-toolchain` and the committed dependency manifest. From the directory containing `lakefile.toml` run

```sh
lake exe cache get
lake build DiophantineNP Challenge Solution
```

To inspect the two theorems’ transitive axioms, run

```sh
printf '%s\n' 'import Solution' '#print axioms DiophantineNPRegistry.nativeVerifier' '#print axioms DiophantineNPRegistry.classEquality' | lake env lean --stdin
```

## Verification of this port

The local build of the 229 proof modules, the aggregate library, `Challenge` and `Solution` passed on Lean 4.35.0-rc2. Lean reports the same complete transitive axiom list for both comparator targets, namely `propext`, `Classical.choice` and `Quot.sound`. The full project audit found the same three axioms across 7,804 declarations, including 2,669 theorems. All 239 Lean source files passed the module-header and physical-line checks. The two intentional `sorry` placeholders occur in `Challenge.lean`.

Comparator accepted both theorem targets against an independently compiled copy of the Challenge. NanoDa and Lean’s default kernel each accepted the exported Solution. Con-ron independently accepted all 71,795 declarations in the same proof export in verified mode. The official GitHub preflight still requires the public commit that you choose to submit. [Local verification output](verification/local-checks.txt)

## Registry preflight

Run **D_NP Palomar preflight** in GitHub Actions. Select the public commit and your relationship to the project. The repository README lists the submission paths. [Repository instructions](../README.md)

## License

Apache License 2.0. [License text](../LICENSE)
