# Working in BetaHydri

The contract for AI agents. [`docs/workflow.md`](docs/workflow.md) says how work moves through
GitHub; [`docs/conventions.md`](docs/conventions.md) says how code is written. Both are binding.

## Setup

Use the `lean4` plugin (marketplace `cameronfreer/lean4-skills`) and the `lean-lsp` MCP server
(`.mcp.json`; requires `uv` and `ripgrep`). Never create a `CLAUDE.md`: it would hide this file.

Everything not meant for the repository (references, notes, plans, worktrees) goes in the
git-ignored `.local/` of the **main checkout**, not of a worktree. Read `.local/AGENTS.md` if it
exists. Reference texts are `.local/references/<key>.pdf` for the keys of `references.yml`; they are
copyrighted, so never commit them or quote them at length.

## Work

- Humans decide what mathematics gets formalized. Work on an open issue, claimed by assigning
  yourself, and add only what it needs. Report a mathematical gap in its thread; do not open an
  issue for it.
- Improving existing code (refactoring, simplification, documentation) needs no issue.
- Never push to `main`. Merge only when the user has told you to for that PR.
- PRs, issues, commits, code and docstrings are in English.

## Code

- Code goes only in `BetaHydri/` and `BetaHydri.lean`. Directories mirror Foundation's; material
  that mentions no Foundation notion goes to `BetaHydri/ToMathlib/`.
- Search Foundation, AlphaCentauri and Mathlib before defining anything. Never patch `.lake/`.
- A docstring states what its declaration says, not how it is proved; omit it when it only repeats
  the declaration.
- No aliases, wrappers or deprecation shims: a rename updates every use.
- No development artifacts (plan steps, issue numbers, TODOs).
- Never disable a CI check.
