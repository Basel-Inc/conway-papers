# Lean artifact: convex moment inversion (BL-CW-001)

This directory is the formal record for Appendix B of *Polynomial-Time
Inversion of Convex Moment Maps with Rational Data*
([preprint](../BL-CW-001-preprint.pdf)). It holds the formal statements, the
nineteen accepted proofs with their SHA-256 hashes, the checker, the toolchain
pins, and the commands that repeat the checks.

## What is and is not machine checked

The Lean kernel has checked Theorem 4 of the paper (target
`convexOriginalPacketAccuracyAndBackends`, proof L23) and the eighteen
statements under it **relative to four hypotheses**. The four hypotheses are
stated in Lean and have no Lean proof here; the paper proves them
conventionally.

| | Open Lean statement | Conventional proof in the paper |
|---|---|---|
| H1 | `convexWeightedInterpolation` | Lemma 2 (Section 5) |
| H2 | `convexBitMatrixInverse` | Proposition 1 |
| H3 | `convexBitEvaluation` | Proposition 2 |
| H4 | `convexShiftedObjectiveApproximation` | Proposition 3 |

A proof that rests on other statements is a theorem of type
`A1 → … → Ak → target`. It uses only the standard axioms, and it proves its
target only if the `Ai` hold. Following every chain below ends in H1 to H4 or
in nothing.

Not formalized: the bound on total bit work (Theorem 5), the passage from
Theorems 4 and 5 to Theorem 1, and the other items listed in Appendix B.5 of
the paper.

## Contents

| Path | What it is |
|---|---|
| `ConwayLane/Nla/Lemmas.lean` | The statements. Targets are `Conway.Targets.<id>`; the definitions they use are `Conway.Shared.<id>`. |
| `ConwayLane/Nla/Defs.lean`, `ConwayLane/Nla/Targets.lean` | The two modules the statements file imports. The statements of this paper do not use their definitions. |
| `ConwayLane.lean` | Root of the Lake library (three imports). |
| `proofs/` | The nineteen accepted proofs, one file per target. Each proves `Conway.Proofs.<id>`. They are checked against the library, not built as part of it. |
| `check/Check.lean` | The proof checker (kernel replay, statement match, axiom audit). |
| `check/Audit.lean` | The audit run on a statement when it was approved (axioms, and integer arithmetic on literals that silently rounds). |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | The pins: Lean 4.35.0 and Mathlib at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. |
| `SHA256SUMS.txt` | SHA-256 of every file above. |
| `replay.sh` | Repeats the checks. |

The statements file is the file the proofs were checked against, unedited. It
therefore also holds thirty declarations for other results of the same
research campaign. The ones this paper uses are named `convex…`: sixteen
definitions and twenty-five targets, of which nineteen have a proof in
`proofs/`, four are H1 to H4, and two (`convexBitMaxAffineOptimization`,
`convexBitRationalObjective`) are not used by the paper and have no proof here.
The `convex…` declarations refer only to one another and to Mathlib.

## The nineteen proofs

The labels are those of Appendix B of the paper, which also gives the
correspondence with its theorems and lemmas (Tables 2 to 4).

| Label | Target and file `proofs/<target>.lean` | Rests on | Checker verdict | SHA-256 (first 12) |
|---|---|---|---|---|
| L2 | `convexCumulativeDenominator` | nothing | `verified_proof` | `d665136f1a3c` |
| L5 | `convexCoefficientSensitivity` | H1 | `conditional_proof` | `b97e222e8635` |
| L6 | `convexObjectiveAnalyticEncoding` | nothing | `verified_proof` | `2b3c9e942ced` |
| L7 | `convexStageAssemblyEstimates` | nothing | `verified_proof` | `54688baf1606` |
| L8 | `convexBitProgramComposition` | nothing | `verified_proof` | `129d662e7b3a` |
| L10 | `convexRecursiveAccuracyEstimates` | L5, L6 | `conditional_proof` | `b427de700859` |
| L11 | `convexOriginalInputBitBounds` | L2 | `conditional_proof` | `1ef4e12b3a88` |
| L12 | `convexNormalRootTransition` | L10 | `conditional_proof` | `a2334cb68d33` |
| L13 | `convexComputedHeavyStage` | L6, L10, L11 | `conditional_proof` | `7b6310aad80b` |
| L14 | `convexRecursivePrefixInvariants` | L10, L11 | `conditional_proof` | `cc00fe901a3e` |
| L15 | `convexRecursiveTraceAccuracyAndSize` | L2, L6, L7, L10, L11, L13, L14 | `conditional_proof` | `b46137ac0f62` |
| L16 | `convexFixedBackendResponses` | H2, H3, H4, L6 | `conditional_proof` | `b1b8e4a81dcf` |
| L17 | `convexGreedyRationalBasisCorrect` | nothing | `verified_proof` | `d605d5382971` |
| L18 | `convexAuxiliaryMatrixInputBounds` | L6 | `conditional_proof` | `c075c8298a4c` |
| L19 | `convexComputedNormalChartAndCalls` | L6, L17, L18 | `conditional_proof` | `d16d8ed527d0` |
| L20 | `convexComputedStageRealizationAndCallCount` | L10, L17 | `conditional_proof` | `1fb5577c1f96` |
| L21 | `convexComputedRecursionTerminationAndTrace` | L14, L20 | `conditional_proof` | `f48bfb14c5cc` |
| L22 | `convexBackendReplyRoundTrips` | nothing | `verified_proof` | `e4f2efb41ae2` |
| L23 | `convexOriginalPacketAccuracyAndBackends` | L6, L10, L11, L15, L16, L17, L18, L19, L20, L21, L22 | `conditional_proof` | `fde123d871e2` |

Full hashes are in `SHA256SUMS.txt`.

## Repeating the checks

Install [elan](https://github.com/leanprover/elan). It reads `lean-toolchain`
and fetches Lean 4.35.0 on first use. Then, in this directory:

```sh
lake exe cache get   # once: downloads Mathlib prebuilt (several GB) instead of compiling it
sh replay.sh         # all nineteen proofs; or: sh replay.sh <target> ... for some of them
```

`replay.sh` verifies the file hashes, builds the statements, and for each
proof runs the two commands below, printing the checker's one-line JSON
verdict. It exits with status 0 only if every proof is accepted. By hand, for
one proof:

```sh
lake build
lake env lean -o Proof.olean proofs/convexCumulativeDenominator.lean
lake env lean --run check/Check.lean Proof.olean convexCumulativeDenominator
```

The verdict is `verified_proof` for a proof that rests on nothing,
`conditional_proof` with the list `cites` for a proof that rests on other
targets, and `rejected` with a reason otherwise. The expected result is the
table above: six `verified_proof` and thirteen `conditional_proof`, with
`cites` equal to the "Rests on" column and axioms within `propext`,
`Classical.choice` and `Quot.sound`.

To audit a statement rather than a proof:

```sh
lake env lean --run check/Audit.lean ConwayLane.Nla.Lemmas Conway.Targets.convexOriginalPacketAccuracyAndBackends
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
- `ConwayLane/Nla/`, `check/` and the three pin files: as of the Conway commit
  that archived proof L23 (`69b2501`, 14 November 2026). The statements file
  is append-only; later statements for other work are not included.
- `ConwayLane.lean` is new. Conway's root file imports the statement modules of
  its other tasks.

`.gitattributes` turns off line-ending conversion for this directory, so a
checkout has the hashed bytes on every platform.

## Replay record

On 30 November 2026 the nineteen files in `proofs/` were compiled again from
this directory and passed through `check/Check.lean`, with Lean 4.35.0 on
Windows 11 (x86-64). Every proof was accepted with the verdict in the table
above: six `verified_proof` and thirteen `conditional_proof`, each `cites`
list equal to the "Rests on" entry, no axiom outside `propext`,
`Classical.choice` and `Quot.sound`, and one statement fingerprint per target
wherever it is proved or cited.

The statements and proofs were compiled with `lean` directly against an
existing build of Mathlib at the pinned revision. `lake exe cache get` and
`lake build` were not run in this directory for that replay.
