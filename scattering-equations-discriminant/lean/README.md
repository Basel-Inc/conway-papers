# Lean artifact: the scattering equations (BL-CW-003)

This directory is the formal record for Appendix B.2 of *The Logarithmic
Discriminant and Monodromy of the Scattering Equations*
([preprint](../BL-CW-003-preprint.pdf)). It holds the formal statements, the
thirty-six accepted proofs behind the eighteen Lean declarations listed there,
with their SHA-256 hashes, the checker, the toolchain pins, and the commands
that repeat the checks.

## What is and is not machine checked

The Lean kernel has checked the eighteen declarations in the table of
Appendix B.2 of the paper. Thirteen of them have proofs that rest on nothing.
The other five rest on eighteen further declarations of the same campaign,
whose proofs are here too. Every chain of citations ends in a proof that rests
on nothing, so no declaration here depends on a statement without a Lean proof.

A proof that rests on other statements is a theorem of type
`A1 → … → Ak → target`. It uses only the standard axioms, and it proves its
target only if the `Ai` hold. Each `Ai` here is the target of another proof in
this directory.

Not formalized: the passage from these statements to the theorems of the paper,
and the other items listed in Appendix B.3 of the paper. The conventional
proofs stand independently of the Lean checks.

## Contents

| Path | What it is |
|---|---|
| `ConwayLane/DoubleCopy/Lemmas.lean` | The statements. Targets are `Conway.Targets.<id>`. The file imports Mathlib only. |
| `ConwayLane.lean` | Root of the Lake library (one import). |
| `proofs/` | The thirty-six accepted proofs, one file per target. Each proves `Conway.Proofs.<id>`. They are checked against the library, not built as part of it. |
| `check/Check.lean` | The proof checker (kernel replay, statement match, axiom audit). |
| `check/Audit.lean` | The audit run on a statement when it was approved (axioms, and integer arithmetic on literals that silently rounds). |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | The pins: Lean 4.35.0 and Mathlib at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. |
| `SHA256SUMS.txt` | SHA-256 of every file above. |
| `replay.sh` | Repeats the checks. |

The statements file is the file of the research campaign in which the results
were developed, unedited. It holds 230 targets and 2 shared definitions
(`Conway.Shared.<id>`). Thirty-six of the targets are proved here. The other
declarations belong to other results of the same campaign and are not used by
the paper. The thirty-six statements refer only to Mathlib, not to the shared
definitions or to one another.

## The thirty-six proofs

The eighteen declarations of Appendix B.2, in the order of its table. "In the
paper" gives the related argument named there.

| Declaration (`proofs/<declaration>.lean`) | In the paper | Cites | Checker verdict | SHA-256 (first 12) |
|---|---|---|---|---|
| `scatteringInteriorJets` | Prop. 4.6, Rem. 4.7 | nothing | `verified_proof` | `0fb49e2f7672` |
| `scatteringCubicFold` | Lemma 4.11, Rem. 4.12 | nothing | `verified_proof` | `46267ed8e537` |
| `softPathGram` | Prop. 5.13, Rem. 5.14 | nothing | `verified_proof` | `beb2442300f4` |
| `blindInsertionResidues` | Rem. 5.14 | nothing | `verified_proof` | `946c220b0e30` |
| `splitDetectorQuartet` | Rem. 2.4 (not used in a proof) | nothing | `verified_proof` | `d58619812532` |
| `sixSquareCalibration` | Rem. 6.11 | nothing | `verified_proof` | `69f4873175ec` |
| `sixSignedTreeRecovery` | Rem. 6.11 | `sixSquareCalibration` | `conditional_proof` | `c7ef2c22d509` |
| `blindScalarExchange` | Prop. 6.14, Rem. 6.20 | nothing | `verified_proof` | `89eb61b4c6b4` |
| `fiveBlindFibres` | Prop. 6.23, Rem. 6.25 | nothing | `verified_proof` | `b04f41a1dcb8` |
| `twoCutScalarLoss` | Rem. 6.28 | nothing | `verified_proof` | `092bc4ddca58` |
| `blindProbeAssembly` | Rem. 6.29 | nothing | `verified_proof` | `246ae32fe5ad` |
| `severalFaceAdjoint` | Prop. 7.10, Rem. 7.11 | nothing | `verified_proof` | `00217a28a726` |
| `sixPointSignedMarkedProduct` | Thm. 7.18, Rem. 7.20 | `sixPointBlindReconstruction`, `sixPointTripleTensor` | `conditional_proof` | `d318ce8adbb4` |
| `sixPointInteriorProduct` | Rem. 7.20 | `sixPointMixedReconstruction`, `sixPointCyclicCoevaluation` | `conditional_proof` | `ad39e9205082` |
| `ramifiedMarkedProduct` | Rem. 7.20 | `sixPointIntervalChart`, `orderedPhysicalSixCuts`, `ramifiedMixedInverse`, `ramifiedFaceAdjoint`, `sixPointRamifiedTrace` | `conditional_proof` | `9fb8d3b37d26` |
| `fiveStateClearedWeights` | Rem. 7.23 | nothing | `verified_proof` | `f2fa40f9b971` |
| `coxEquationPrime` | Thm. A.4, Rem. A.10 | nothing | `verified_proof` | `6eb8bdb95d84` |
| `coxLaurentChart` | Thm. A.6, Rem. A.10 | `coxEquationPrime` | `conditional_proof` | `d44cdd7218b5` |

The eighteen supporting declarations, which the paper does not name.

| Declaration (`proofs/<declaration>.lean`) | Cited by | Cites | Checker verdict | SHA-256 (first 12) |
|---|---|---|---|---|
| `sixPointCriticalFrame` | `sixPointResidueProduct`, `sixPointResidueDuality`, `sixPointMixedReconstruction`, `sixPointCyclicCoevaluation`, `sixPointBlindReconstruction` | nothing | `verified_proof` | `2756fb2bb1c1` |
| `logarithmicPathChart` | `sixPointIntervalChart` | nothing | `verified_proof` | `92a050435a2c` |
| `sixPointWordSpan` | `sixPointResidueProduct`, `sixPointBlindReconstruction` | nothing | `verified_proof` | `6d4e51352284` |
| `sixPointResidueProduct` | `sixPointChannelReconstruction`, `sixPointMixedReconstruction`, `sixPointTripleAdjoint`, `sixPointBlindReconstruction` | `sixPointCriticalFrame`, `sixPointWordSpan` | `conditional_proof` | `b6430e9e0852` |
| `sixPointResidueDuality` | `sixPointMixedReconstruction`, `sixPointCyclicCoevaluation`, `sixPointBlindReconstruction` | `sixPointCriticalFrame` | `conditional_proof` | `a87b919a2691` |
| `intervalPivotAtlas` | `sixPointIntervalChart` | nothing | `verified_proof` | `c3f17efdf8b5` |
| `sixPointChannelReconstruction` | `sixPointMixedReconstruction` | `sixPointResidueProduct` | `conditional_proof` | `e2ecd2310f3d` |
| `sixPointRamifiedTrace` | `ramifiedMarkedProduct`, `ramifiedFaceAdjoint` | nothing | `verified_proof` | `df701e0f7b0e` |
| `sixPointMixedReconstruction` | `sixPointInteriorProduct` | `sixPointChannelReconstruction`, `sixPointCriticalFrame`, `sixPointResidueProduct`, `sixPointResidueDuality` | `conditional_proof` | `39b01f8c3696` |
| `ramifiedMixedInverse` | `ramifiedMarkedProduct` | nothing | `verified_proof` | `bedf07a44d41` |
| `sixPointGradientBezout` | `sixPointCyclicCoevaluation` | nothing | `verified_proof` | `0c70e0a7b7da` |
| `sixPointCyclicCoevaluation` | `sixPointInteriorProduct` | `sixPointCriticalFrame`, `sixPointResidueDuality`, `sixPointGradientBezout` | `conditional_proof` | `70e2ec714db8` |
| `sixPointIntervalChart` | `ramifiedMarkedProduct` | `logarithmicPathChart`, `intervalPivotAtlas` | `conditional_proof` | `736ad2d88fd1` |
| `orderedPhysicalSixCuts` | `ramifiedMarkedProduct` | nothing | `verified_proof` | `f70d9cdf8be7` |
| `ramifiedFaceAdjoint` | `ramifiedMarkedProduct` | `sixPointRamifiedTrace` | `conditional_proof` | `67ecf725d4b3` |
| `sixPointTripleAdjoint` | `sixPointBlindReconstruction` | `sixPointResidueProduct` | `conditional_proof` | `8ab9f1874805` |
| `sixPointBlindReconstruction` | `sixPointSignedMarkedProduct` | `sixPointWordSpan`, `sixPointTripleAdjoint`, `sixPointCriticalFrame`, `sixPointResidueProduct`, `sixPointResidueDuality` | `conditional_proof` | `009e33c10be7` |
| `sixPointTripleTensor` | `sixPointSignedMarkedProduct` | nothing | `verified_proof` | `2a1f882fb918` |

Full hashes are in `SHA256SUMS.txt`.

## Repeating the checks

Install [elan](https://github.com/leanprover/elan). It reads `lean-toolchain`
and fetches Lean 4.35.0 on first use. Then, in this directory:

```sh
lake exe cache get   # once: downloads Mathlib prebuilt (several GB) instead of compiling it
sh replay.sh         # all thirty-six proofs; or: sh replay.sh <target> ... for some of them
```

`replay.sh` verifies the file hashes, builds the statements, and for each
proof runs the two commands below, printing the checker's one-line JSON
verdict. It exits with status 0 only if every proof is accepted. By hand, for
one proof:

```sh
lake build
lake env lean -o Proof.olean proofs/scatteringInteriorJets.lean
lake env lean --run check/Check.lean Proof.olean scatteringInteriorJets
```

The verdict is `verified_proof` for a proof that rests on nothing,
`conditional_proof` with the list `cites` for a proof that rests on other
targets, and `rejected` with a reason otherwise. The expected result is the
two tables above: twenty-two `verified_proof` and fourteen
`conditional_proof`, with `cites` equal to the "Cites" column and axioms within
`propext`, `Classical.choice` and `Quot.sound`. Building the statements takes
a few minutes, and the slowest proofs about a minute and a half each.

To audit a statement rather than a proof:

```sh
lake env lean --run check/Audit.lean ConwayLane.DoubleCopy.Lemmas Conway.Targets.scatteringInteriorJets
```

## What the checker does

`check/Check.lean` is given a compiled proof file and a target id. It

1. reads the compiled file's declarations without running any of its code;
2. imports the modules it names from the library only, and requires
   `Conway.Targets.<id>` to be a proposition defined in the statements library,
   never in the proof file;
3. replays every declaration of the proof file through the Lean kernel;
4. requires `Conway.Proofs.<id>` to be a theorem whose type is exactly the
   target, or `A1 → … → Ak → target` where each `Ai` is another target of the
   statements library;
5. collects the axioms the theorem depends on by walking the replayed
   declarations, and allows only `propext`, `Classical.choice` and
   `Quot.sound`;
6. reports a fingerprint of the statement of the target and of each cited
   target, so that the statement one proof assumes can be matched with the
   statement another proof establishes.

Its list of trusted modules also names statement modules of other research
tasks, which are not in this directory.

## Provenance

The files come from Conway, the research harness in which the result was
developed (a private repository), and are copied without modification.

- `proofs/`: byte-identical to the accepted submissions as archived in Conway;
  each file's SHA-256 equals the hash recorded there.
- `ConwayLane/DoubleCopy/Lemmas.lean`, `check/` and the three pin files: as of
  the Conway commit that archived the proofs (`b18f25e`, 13 December 2026).
  The statements file is append-only: each proof was checked against an
  earlier, shorter version of it, and the later versions only add
  declarations.
- `ConwayLane.lean` is new. Conway's root file imports the statement modules of
  its other tasks.

`.gitattributes` turns off line-ending conversion for this directory, so a
checkout has the hashed bytes on every platform.

## Replay record

On 15 December 2026 the thirty-six files in `proofs/` were compiled again from
this directory and passed through `check/Check.lean`, with Lean 4.35.0 on
Windows 11 (x86-64). Every proof was accepted with the verdict in the tables
above: twenty-two `verified_proof` and fourteen `conditional_proof`, each
`cites` list equal to the "Cites" entry, no axiom outside `propext`,
`Classical.choice` and `Quot.sound`, and one statement fingerprint per target
wherever it is proved or cited. Each fingerprint equals the one recorded when
the proof was first checked, against the shorter statements file of that time.

The statements and proofs were compiled with `lean` directly against an
existing build of Mathlib at the pinned revision. `lake exe cache get` and
`lake build` were not run in this directory for that replay.
