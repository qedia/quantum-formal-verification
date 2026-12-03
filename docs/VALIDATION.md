# Local packaging validation

The paper-only snapshot was validated on 14 November 2026 with the pinned
Lean 4.33.0-rc1 toolchain and unchanged locked dependency revisions.

- The selected `Qhl` aggregate and all three supplied audit scripts pass
  serial `lean -j1 -M4200` checks. Byte-identical checked dependencies from the
  affected development build are reused; this is incremental validation,
  not a cold dependency build or a performance measurement.
- The source, subnormalized Accum2 and syntax audits check definedness,
  source-rule dependencies, soundness interfaces and the original endpoints
  of all eleven paper examples. Only `propext`, `Classical.choice` and
  `Quot.sound` are permitted as logical axioms.
- All 252 selected Lean source modules match the checked development source
  byte for byte. No theorem statement, program, assertion or mathematical
  proof outline is changed for packaging. The shared assertion laws replace
  duplicate interpretation proofs; their definedness premises are preserved.
- Parallel Hadamard retains its counted while program. The paper RUS
  quantitative contract retains N ≥ 1.
- The metrics classifier self-check passes. The paper closure has 250 modules,
  19,066 Spec lines and 17,835 Proof lines. Two further modules support the
  supplied regression checks and are excluded from those counts.
- Selected source digest:
  `c02eaa17d05644a79a5af4fec3ab9202dd7d85b337e94d4102a69af4852f70d0`.

The archive excludes Git history, build products, private-repository controls,
conversations, VCG, QEC, Shor and standalone QSP examples. Shared reflection
and spectral dependencies required by the quantum-walk example remain.
Bibliographic attribution is preserved. Build and audit commands are in README.md.
