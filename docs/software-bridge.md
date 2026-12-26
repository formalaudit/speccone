# Reviewing software contracts

The software bridge reads explicit source contracts. Start with paired examples in [the fixtures](../tests/fixtures/software_bridge). The weakened sort guarantees ordered output. An empty list satisfies that condition even when the input contains records. Compare the faithful version's multiplicity and equal-key order guarantees.

```sh
base=tests/fixtures/software_bridge
speccone scan "$base/sorting/drifted" --backend dafny --format ledger
speccone scan "$base/sorting/faithful" --backend verus --format sarif
speccone scan "$base" --backend software --format html > contracts.html
```

## Choosing a reader

| Backend | Files and behavior |
| --- | --- |
| `lean` | Full Lean engine. Use this for claim mappings, TeX, root selection, proof closures, exports and dossiers. |
| `dafny` | Only `.dfy`. Reads methods, functions, predicates, lemmas, frames, invariants and selected trust attributes. |
| `verus` | Only `.rs`. Reads explicit `verus!` token trees, contracts and selected trust attributes. Missing blocks produce diagnostics. |
| `software` | Reads all three suffixes with the bridge. Its Lean adapter is a smaller source reader. |
| `auto` | The default. A `.dfy` file, an explicit Verus block or a recognized Verus trust attribute selects the bridge. Plain Rust is ignored. Otherwise the full Lean engine handles the input. |

A mixed tree scanned with the bridge receives one ledger and one SARIF run. For full Lean provenance run a separate `--backend lean` scan. Options specific to the full engine are rejected in bridge mode. Explicit language filters fail on an empty selection. Only the full Lean reader accepts tar archives.

## Interpreting one finding

The bare ledger uses `lsa.ledger/2.0`. Each row identifies its language, declaration, source contract and unreviewed evidence. SARIF links to the row through `properties.obligationId` and `properties.claimId`. HTML links point to the same obligation. Positions are one-based lines and Unicode code-point columns. Byte offsets are zero-based UTF-8 intervals with an exclusive end. Missing guarantees are anchored on a surviving clause or declaration name. Check the whole declaration.

| Suffix | Question |
| --- | --- |
| T0 | Does verification rely on an assumption, bypass or trust boundary? Check `trust_block`. |
| T1 | Can the conjunctive input constraints hold together? |
| T2 | Is the conclusion supplied as an input? |
| T3 | Are expected postconditions, invariants or frame constraints missing or changed? |
| T4 | Is a Dafny ghost guarantee disconnected from executable results? |

Prefixes are `LEAN-`, `DFY-` and `VRS-`. These identifiers are local to the scanner. The [review taxonomy](rules.md) and the [rollout rules](rlvr.md) have different meanings. Explicit trust blocks produce `TRUST_BLOCK`, other rows remain `REVIEW`. An unrecognized name may hide a missing guarantee. A familiar name such as `Permutation` can hide a constant-true predicate.

## Source baselines and Python API

```python
from speccone.backends.software_bridge import scan, to_html, to_sarif

ledger = scan("tests/fixtures/software_bridge", backend="verus")
assert ledger["summary"]["by_language"] == {"verus": 8}
assert len(to_sarif(ledger)["runs"][0]["results"]) == 4
assert "Review locations" in to_html(ledger)
```

For the bridge's optional syntactic comparison, run

```sh
python3 -m speccone.backends.software_bridge current --baseline previous --format sarif
```

Match relative paths and unique names and declaration kinds. Whitespace and comments are ignored. Added requirements, removed guarantees or invariants and changed read/write frames are review prompts. Missing and ambiguous targets produce diagnostics. Function bodies are outside this comparison. The module entrypoint exits 2 on coverage gaps or input errors and can exit 1 for `--fail-on trust` or `--fail-on warning`. The unified `speccone scan` command reports findings as data. Inspect the diagnostics before drawing conclusions.

The [benchmark](../SOFTWARE_BRIDGE_BENCHMARK.md) lists the exact source locations. [The 151 bridge tests](../tests/test_software_bridge.py) include schema validation, byte-span round trips and adversarial controls. No verifier is invoked.
