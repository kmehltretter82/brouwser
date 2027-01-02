# Certificate format and independent replay

Brouwser exchanges certificates in the `lean2zfc.izf.v1` JSON format shared
with [lean2zfc](UPSTREAM.md). A verifier always receives three separate inputs:
the **certificate file**, a separately reviewed **expected statement file**,
and an explicitly selected **theory** (`izf` or `izf with brouwer`). A
certificate's own header never grants axiom permissions.

## Independent replay without Lean or Leap

[`scripts/replay.py`](../scripts/replay.py) is a standalone Python 3 checker
using only the standard library. It requires no Lean, Leap, Lake or build
cache.

```sh
python3 scripts/replay.py izf CERT STMT
python3 scripts/replay.py izf with brouwer CERT STMT
```

Optional resource limits apply to each input file:

```sh
python3 scripts/replay.py --max-bytes 16777216 --max-depth 512 izf CERT STMT
```

Exit status is `0` when accepted, `1` when rejected (with `REJECTED: ...` on
stderr) and `2` on invalid command-line arguments.

## JSON specification (`lean2zfc.izf.v1`)

Both files must be valid UTF-8 JSON with no duplicate object keys, no extra
fields, no non-standard numeric constants (`NaN`, `Infinity`) and no nesting
beyond the configured depth limit. Every integer field (`i`, `j`, `index`,
`witness`) must be a non-negative integer (booleans and floats are rejected).

### Certificate envelope

The certificate file is a JSON object with exactly five fields:

| Field | Value |
| --- | --- |
| `format` | `"lean2zfc.izf.v1"` |
| `logic` | `"intuitionistic"` |
| `theory` | `"izf"`, `"izf+brouwer"` or `"none"` (must match the caller's policy) |
| `statement` | A closed `Formula` (must equal the separately supplied expected statement) |
| `proof` | A `Proof` derivation tree |

The expected statement file contains a bare `Formula` JSON value.

### Formulas

Variables use de Bruijn indices with `0` for the innermost binder.

| Encoding | Meaning |
| --- | --- |
| `"bot"` | Falsity ($\bot$) |
| `{"mem": {"i": Nat, "j": Nat}}` | Membership ($x_i \in x_j$) |
| `{"eq": {"i": Nat, "j": Nat}}` | Equality ($x_i = x_j$) |
| `{"imp": {"p": Formula, "q": Formula}}` | Implication ($p \to q$) |
| `{"conj": {"p": Formula, "q": Formula}}` | Conjunction ($p \land q$) |
| `{"disj": {"p": Formula, "q": Formula}}` | Disjunction ($p \lor q$) |
| `{"all": {"body": Formula}}` | Universal quantification ($\forall x, \text{body}$) |
| `{"ex": {"body": Formula}}` | Existential quantification ($\exists x, \text{body}$) |

### Axioms

Fixed axioms are bare strings: `"extensionality"`, `"empty"`, `"pairing"`,
`"union"`, `"powerset"`, `"infinity"`.

Schema instances are single-key objects whose parameter formulas are expanded
with capture-avoiding de Bruijn renaming (matching [Axioms.lean](../Brouwser/IZF/Axioms.lean)
and [Brouwer.lean](../Brouwser/IZF/Brouwer.lean)):

- `{"separation": {"predicate": Formula}}` — predicate sees `z, A, parameters...`
- `{"collection": {"relation": Formula}}` — relation sees `y, x, A, parameters...`
- `{"setInduction": {"predicate": Formula}}` — predicate sees `x, parameters...`
- `{"weakContinuity": {"relation": Formula}}` — relation sees `n, a, ω, parameters...` (permitted only in `izf with brouwer`)

The two report renderers use the names above for the schema arguments.
`param0` is the nearest variable in the context outside the schema, followed
by `param1` and so on. Nested quantifiers introduce `u0`, `u1`, … in order.
The brackets after each named formula show the exact indexed term. For
example, `Separation for z ∈ param0 → ⊥ [#0 ∈ #2 → ⊥]` skips the schema's
domain A at index 1. These names are local to each instance. The JSON
stores only indices.

### Proof rules

Hypotheses are indexed from `0` (most recent first) and shift when entering
a variable binder (`allI`, `exE`, `fresh`). Every rule validates variable
scope, hypothesis bounds and exact formula equality:

- `{"hyp": {"index": Nat}}`
- `{"ax": {"a": Axiom}}`
- `{"absurd": {"goal": Formula, "d": Proof}}`
- `{"impI": {"premise": Formula, "body": Proof}}`
- `{"impE": {"f": Proof, "x": Proof}}`
- `{"andI": {"l": Proof, "r": Proof}}`
- `{"andL": {"d": Proof}}`, `{"andR": {"d": Proof}}`
- `{"orL": {"right": Formula, "d": Proof}}`, `{"orR": {"left": Formula, "d": Proof}}`
- `{"orE": {"d": Proof, "l": Proof, "r": Proof}}`
- `{"allI": {"body": Proof}}`, `{"allE": {"i": Nat, "d": Proof}}`
- `{"exI": {"body": Formula, "witness": Nat, "d": Proof}}`
- `{"exE": {"goal": Formula, "existence": Proof, "branch": Proof}}`
- `{"eqRefl": {"i": Nat}}`
- `{"eqSubst": {"body": Formula, "e": Proof, "d": Proof}}`
- `{"fresh": {"goal": Formula, "d": Proof}}`

## Known limitations and trust boundaries

- The independent checker verifies that the encoded proof derives the exact
  supplied closed statement in the selected first-order theory. It does not
  verify that the statement matches a Lean source theorem; review the
  statement mapping separately.
- `scripts/replay.py` is tested against the Lean reference checker across all
  fixtures, source-derived examples and adversarial inputs, but is not itself
  mechanically verified.
- Default safety limits are 16 MiB per file and JSON nesting depth 512
  (the hard cap for `--max-depth` is 512 so recursive checking stays well
  within Python's call stack).

## Output paths

The shared IZF writer checks the proof and both destinations before writing.
It resolves existing symlinks and parent directories, rejects dangling
symlinks and non-regular files, and rejects potential hard-link aliases.
Lean exposes link counts, sizes and modification times, so two independent
multiply linked files with matching metadata can be rejected. Use distinct
filenames in a trusted, stable directory. The checks do not make a pair
of writes atomic or cover concurrent path changes. The writer reserves
new paths by exclusive creation before writing the payload. This lets
the filesystem detect aliases that differ only by case or normalization.
If a reservation fails, it removes the entries it just created.
