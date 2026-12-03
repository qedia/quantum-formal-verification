# QEDIA: anonymous proof-script supplement

This snapshot contains the QHL+ formalization and the eleven verified examples
in the paper. `Qhl.lean` imports the selected paper library and examples.
It does not include the separate VCG/SMT project, unrelated examples, manuscript
revision history, agent conversations, credentials, or build products.

## Build and check

Install Lean's `elan` toolchain manager and Python 3.10 or later. The toolchain
is pinned by `lean-toolchain`; all external source revisions are pinned by
`lake-manifest.json`. From this directory run:

```sh
lake exe cache get
lake build Qhl
lake env lean -j1 scripts/qedia_source_audit.lean
lake env lean -j1 scripts/accum2_subnormalized_audit.lean
lake env lean -j1 scripts/qedia_syntax_migration_audit.lean
python3 scripts/qedia_metrics.py --self-check
python3 scripts/qedia_metrics.py --files
```

The initial dependency setup requires network access to public Lean/mathlib
packages. No AI account, external solver, private repository or private file is
needed to check the supplied proofs. `cache get` retrieves dependency artifacts;
`lake build Qhl` checks/builds the selected local import graph. Lean sources and
proofs are included, so cached artifacts are not required for local modules.
The archive contains no `.lake` directory. This supplement checks the supplied
proofs; it does not replay historical agent interactions or measure agent-design
performance.

The source audit checks definedness and the Frame interface. The accumulation
audit checks subnormalized Accum2 and its Frame consequence. The syntax audit
checks all eleven examples' source-rule dependencies and original endpoints,
including definedness controls. It rejects unexpected axioms and verifies that
the exported endpoints use the formula-level proofs. The permitted logical
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Paper-to-source map

| Paper component | Source entry |
| --- | --- |
| L0: mathematics and quantum mechanics | `Qhl/Foundations`, `Qhl/HSpace`, `Qhl/Register`, `Qhl/Gate`, `Qhl/Dirac`, `Qhl/SuperOp` |
| L1: program syntax and semantics | `Qhl/Program/Syntax.lean`, `Qhl/Program/Step.lean`, `Qhl/History` |
| L2: assertions and proof rules | `Qhl/Syntax`, `Qhl/Logic/Source` |
| Soundness | `Qhl/Logic/Source/RulesSoundness.lean`: `Qhl.ParDerivable.sound`, `Qhl.TotDerivable.sound` |

The example files below are under `Qhl/Examples/`. Helper modules are included
only when required by these entries, the selected library, or the regression
checks. The checked declarations retain all their hypotheses; see their full
Lean types for the admitted input and parameter domains.

| Example | File | Selected declaration |
| --- | --- | --- |
| Bell state | `BellStateTriple.lean` | `Qhl.BellProgram.bellValid` |
| Parallel Hadamard | `ParallelHadamardTriple.lean` | `Qhl.ParallelHadamardSource.phDeriv` |
| QFT | `QFTComplete.lean` | `Qhl.QFTCompleteSource.qftAllInputDeriv` |
| Inverse QFT | `InverseQFTClassicalTriple.lean` | `Qhl.InverseQFTClassicalSource.iqftRevDeriv` |
| QPE | `QPEClassicalTriple.lean` | `Qhl.QPEClassicalSource.qpeDeriv` |
| Cluster state | `ClusterStateTriple.lean` | `Qhl.ClusterStateTriple.clusterSourceDeriv` |
| Repeat-until-success | `BoundedRUSTriple.lean` | `Qhl.BoundedRUS.rusClassicalSourceDeriv`, `rusClassicalSuccessSourceDeriv` |
| Trotter | `TrotterTFIMClassicalTriple.lean` | `Qhl.TrotterTFIMClassical.approxSourceDeriv` |
| Bravyi–Kitaev | `BKTransformPartialTriple.lean` | `Qhl.BKTransformIntervals.partialFormulaDeriv` |
| LCU | `HubbardLCUCoherentInitialized.lean` | `Qhl.HubbardLCUCoherent.originalDeriv` |
| Quantum walk | `HubbardWalkTriple.lean` | `Qhl.HubbardWalk.specification` |

The selected examples are exactly those in the latest paper: Bell state, PH,
QFT, IQFT, QPE, cluster state, RUS, Trotter, BK, LCU, and quantum walk.
There is no standalone QSP or Shor example in this archive. Three shared
spectral/reflection modules used by the quantum walk retain the historical
namespace `Qhl.HubbardQSPPolynomialData`; these are dependencies of the current
walk proof, not a QSP program or an additional example.

See [the metrics policy](docs/QEDIA_METRICS.md) for the Spec/Proof counts.
The 250-module paper closure is distinguished from two additional modules used
by the supplied regression checks. Packaging preserves the existing Lean source
files byte for byte; only the aggregate import entry, audit selection and packaging documentation
are selected for this supplement.

## Dependencies and attribution

Lean and mathlib, and the transitive dependencies pinned in the manifest, retain
their upstream licenses. They are downloaded separately, not vendored here.
Source comments identifying related CoqQ definitions and published mathematical
results are preserved. This review snapshot does not grant a new public
redistribution license.
