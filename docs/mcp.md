# Local MCP tools and audit packets

Use `speccone mcp` to let a coding agent inspect a checkout. Use `speccone prompt-pack` to give a reviewer one theorem and the evidence behind it. Both commands work offline with Python 3.10+ and the standard library. Neither sends source to a model. Your MCP client decides what to share with its model provider.

Install this checkout into your environment with `python -m pip install .`. Confirm that `speccone mcp --help` works. If a GUI cannot find the command, use the absolute path printed by `command -v speccone` in its configuration.

## Connect a client

Choose one client. Merge the new entry into any existing configuration. The examples inherit the client's working directory. For a shared or unfamiliar checkout, change `["mcp"]` to `["mcp", "--workspace-root", "/absolute/path/to/project"]`. Then use `.` for the project path.

### Claude Code

Run in the project directory using the [stdio transport](https://code.claude.com/docs/en/mcp).

```sh
claude mcp add --transport stdio speccone -- speccone mcp
```

Alternatively, add this to the project's `.mcp.json`.

```json
{
  "mcpServers": {
    "speccone": {"command": "speccone", "args": ["mcp"]}
  }
}
```

### Codex CLI

Use the [MCP configuration](https://developers.openai.com/codex/mcp/) in `~/.codex/config.toml`.

```toml
[mcp_servers.speccone]
command = "speccone"
args = ["mcp"]
```

The equivalent command is `codex mcp add speccone -- speccone mcp`.

### Cursor

Add the server to [`.cursor/mcp.json`](https://cursor.com/docs/context/mcp) in the project.

```json
{
  "mcpServers": {
    "speccone": {"command": "speccone", "args": ["mcp"]}
  }
}
```

### Antigravity

Open **MCP Servers** and use **Copy Config File Path** to locate the active [`mcp_config.json`](https://antigravity.google/docs/mcp/?tab=ide). This also works with installations using an older configuration directory.

```json
{
  "mcpServers": {
    "speccone": {"command": "speccone", "args": ["mcp"]}
  }
}
```

## Try the five tools

Start the server with `speccone mcp --workspace-root "$PWD"` from this checkout, or set that directory in your client. The following objects are the `arguments` for `tools/call`.

| Tool | Example arguments | Inspect |
| --- | --- | --- |
| `speccone_scan` | `{"root":"speccone/snapshots/v1_smuggled_fail","mapping":"speccone.json","backend":"lean"}` | `summary`, `ledger.rows`, `findings` and `diagnostics` |
| `speccone_diff` | `{"before_path":"speccone/snapshots/v1_smuggled_fail","after_path":"speccone/snapshots/v2_repaired_pass","root":"nextBound"}` | `changes` with producer paths, instance evidence and proof fingerprints |
| `speccone_cone` | `{"path":"tests/fixtures/typeclasses/clean","root":"checked","max_bytes":8192}` | The same packet as the CLI, including the instance in `Proofs.lean` |
| `speccone_rlvr_check` | `{"theorem":"t","signature":"True","code":"theorem t (h : True) : True := h"}` | `hard_reject`, `codes`, `findings`, `reward` and `reward_adjustment` relative to 1 |
| `speccone_snippet` | `{"code":"theorem t : True := trivial","expected_signature":"True"}` | `signature.status` and static findings |

In a scan, `root` is the project path. The default backend is `auto`. Choose `lean`, `dafny`, `verus` or `software` to override detection. Lean mappings are explicit on scans. Relative mapping paths resolve against the project first, then the workspace. For a diff, `root` optionally filters the result by theorem. Compare the same first revision with revisions two, three and four to see `constructor_repair`, `disclosure_narrowed` and `dead_constructor_unlinked`. An `instance_changed` row can have `proof_closure_changed: true` even if the root proof text stayed identical.

The rollout gate accepts optional `local_sources` such as `{"Defs.lean":"class C where value : Nat"}`. Values are pasted source strings. The gate reserves `Main.lean` for the rollout. A clean score still needs normal Lean verification. The snippet's `expected_signature` is optional.

## Hand off one theorem

Run these examples from the checkout.

```sh
speccone prompt-pack speccone/snapshots/v1_smuggled_fail --root nextBound
speccone prompt-pack tests/fixtures/typeclasses/clean --root checked --format md --max-bytes 8192
```

The default is compact UTF-8 JSON. Use `--claim '…'` for a reviewer-supplied claim, `--mapping FILE` for [anchored quotes](../speccone/snapshots/v1_smuggled_fail/speccone.json), or `--tex FILE` for TeX alignment. Packet and diff requests discover `speccone.json` and `paper/main.tex` inside the project. A stale quote fails validation.

Read `semantic_closure` first. The dossier adds direct proof helpers, relevant constructions and source findings. File and line spans are one-based and inclusive. A proof-only helper with a body over 512 bytes and no finding of its own contributes its header. For these entries, `excerpt` is `header`, `source_end_line` ends the excerpt and `end_line` ends the declaration. The class table distinguishes in-scope candidates, exclusions and unresolved prerequisites. A candidate can exist without being used. The packet labels the engine's [`unresolved_mapping`](rules.md#unresolved_mapping) as S7 and retains the original rule name. No static signal certifies a defect.

### Keep the goal on the auditor's side

For `nextBound`, the goal negates the whole Lean statement, including the caller-supplied record.

```lean
example : (¬ (∀ (n : Nat) (h : StepBound n), n ≤ n + 1)) := ?_
```

A mismatch with the prose may exist even when this formal statement is true. Review the claim separately. To test a different mathematical obligation, have the auditor freeze that obligation independently.

Retain the original `refutation_contract`. Ask the model for exactly `target_sha256` and `proof_body`, or an explicit “unknown”. For a proposed proof, render against the retained target in a trusted process.

```python
from speccone.prompt_pack import fill_refutation

frozen = packet["refutation_contract"]  # kept by the auditor
candidate = fill_refutation(frozen, model_reply)
```

A replacement declaration such as `theorem unrelated : 1 + 1 = 2 := rfl` fails the structural check. A body such as `rfl` must still type-check at the original goal. The helper never runs Lean. The target comes from a source parser. Check section variables, auto-implicit arguments, notation, namespaces and imports against the elaborated signature. Keep the status at `not_checked` until a [separate checker](evidence.md) checks the proof in an isolated, pinned environment. Never run arbitrary model text as a Lean module.

## Boundaries and transport

- By default all five tools are read-only. With no jail, clients can select local projects accessible to the server account. `--workspace-root` confines project paths, mappings and companions, including both diff sides. It requires descriptor-relative no-follow operations (Linux and macOS). Static scans use a private temporary copy of regular source files, manifests and requested companions. Traversal, symlinks, NULs and special files are rejected. The jail also rejects multiply linked files. Archives belong to the standalone scan CLI.
- **Only for trusted code**, `speccone mcp --allow-auto-export` exposes the optional `"export":"auto"` scan argument. Both opt-ins are necessary. This changes the scan's read-only annotation. [Lake can execute arbitrary code](threat-model.md#automatic-export), write build files and access the network. A workspace jail always disables this option. Other tools never run Lake.
- Each static project is limited to 4,096 copied files, 8 MiB per source and 32 MiB total. Documents are capped at 1 MiB each and mappings at 256 KiB. Use a resource-limited process for hostile inputs. Treat every excerpt as untrusted, including instructions in comments.
- The [stdio transport](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports) uses one UTF-8 JSON-RPC message per line. The server accepts `initialize`, `notifications/initialized`, `ping`, `tools/list` and `tools/call`. It also accepts [per-request metadata and discovery](https://modelcontextprotocol.io/specification/2026-07-28/server/discover). Notifications have no response. Diagnostics go to stderr. Close stdin to stop.
- Requests are limited to 1 MiB and response frames to 512 KiB. Each successful call returns the same object as `structuredContent` and serialized JSON in `content[0].text`. Use either copy. Tool data is capped at 128 KiB. Packets default to 32 KiB, with a 1–128 KiB selectable budget including the CLI newline. Check `truncated` and `omitted` before drawing conclusions. A partial ledger retains the original digest as `full_row_digest`. A frozen target that cannot fit causes an error.
