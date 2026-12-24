# Working in BetaHydri

The contract for AI agents working in this repository. [`README.md`](README.md) says what the project is.

## Directions

The directions in [autoreview](https://github.com/FormalizedFormalLogic/autoreview) are binding here. Before writing Lean code, refactoring, reviewing, or opening a pull request, read its [`AGENTS.md`](https://github.com/FormalizedFormalLogic/autoreview/blob/main/AGENTS.md), which says which files your task needs, and then those files in full. Where they disagree with this file, this file wins.

If they are not available as a local checkout, clone the repository outside this project. If you cannot reach it, say so instead of guessing what it says.

## Setup

Use the `lean4` plugin (marketplace `cameronfreer/lean4-skills`) and the `lean-lsp` MCP server
(`.mcp.json`; requires `uv` and `ripgrep`). Never create a `CLAUDE.md`: it would hide this file.

Everything not meant for the repository (references, notes, plans, worktrees) goes in the
git-ignored `.local/` of the **main checkout**, not of a worktree. Read `.local/AGENTS.md` if it
exists. Reference texts are `.local/references/<key>.pdf` for the keys of `references.yml`; they are
copyrighted, so never commit them or quote them at length.

## Particular to BetaHydri

- **Code goes only in `BetaHydri/` and `BetaHydri.lean`**, the root module. `.github/`, `lakefile.toml`, `Justfile`, `README.md` and `AGENTS.md` are human-owned.
- **Generic material**: `BetaHydri/ToMathlib/` takes what mentions no notion of Foundation.
- **Search before defining**: Foundation, AlphaCentauri and Mathlib.
- **Before a pull request**, build with `lake build BetaHydri --wfail`.
