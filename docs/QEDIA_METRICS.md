# Source metrics

Run `python3 scripts/qedia_metrics.py --files`. The eleven example roots and
framework roots are specified in that script. Transitive local dependencies
are counted once; external packages and the extra regression checks are excluded.
The source digest identifies the measured input without Git history.

Spec counts declaration headers, definitions and other code outside theorem
proof bodies. Proof counts nonblank lines after a theorem, lemma, example or
proof-mode instance's top-level `:=`. Comments and blank lines are excluded.
A statement and proof sharing one physical line count as Spec. These are
supporting-source counts, not proof-outline lengths or counts of obligations.
`--self-check` tests the counter's representative lexical cases.

Current selected source: 250 modules; 19,066 Spec and 17,835 Proof lines.
QFT supporting source: 481 Spec and 393 Proof lines.
Trotter supporting source: 612 Spec and 429 Proof lines. The quantum-walk example
remains the selected final example. See VALIDATION.md for the source digest
and actual check scope.
