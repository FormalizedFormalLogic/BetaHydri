# Workflow

Every step of the work is a GitHub object: an issue, a branch, a pull request, a review.

## Roles

- **Humans** decide what to formalize by opening issues, own `docs/`, `.github/`, `lakefile.toml`,
  `Justfile`, `AGENTS.md` and `README.md`, and merge. A PR touching these needs a human approval.
- **AI agents** claim issues, write the code under `BetaHydri/`, and open, review and address PRs.

## Issues

An issue is one task of pull-request size: the source reference, the informal statement, what
Foundation already provides, and optionally a Lean signature. Claim it by assigning yourself; a
claim with no PR and no activity for 14 days may be released by anyone, with a comment.

An issue labelled `definition only` is one PR. Any other issue is a theorem and takes two:

1. `statement-formalized`: the statement as an `axiom`, forgiven in `forgive.yml`, reviewed for
   faithfulness to the source.
2. `proof-formalized`: the `axiom` becomes a `theorem` and its `forgive.yml` entry is removed.

The other labels are `infrastructure`, `refactor` (neither adds mathematics) and `update-deps`.

## Pull requests

- Branch from `main` as `<n>-<slug>`, or `<slug>` without an issue. Do not stack on an unmerged PR.
- Title: `<type>: <subject>`, `<type>` one of `add | fix | refactor | doc | ci | chore | deps`, no
  scope. It becomes the commit on `main`. Lean identifiers in backticks, mathematics in TeX.
- Body: `Closes #<n>`, what landed, and that an AI agent wrote it. Every commit carries a
  `Co-Authored-By` trailer for the model. Comment your session's link on the PR.
- A red check is fixed in the PR, never worked around.

## Dependency pins and Foundation

Only [`update-deps.yml`](../.github/workflows/update-deps.yml) moves `lake-manifest.json` and
`lean-toolchain`, forward only, in a PR labelled `update-deps`. A bump that breaks the build is
repaired on that branch, ahead of any issue. Delete local material that an upstream has absorbed;
move here what an upstream deleted and this library still uses.
