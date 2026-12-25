# Publishing on GitHub

Repository name: **`Meir-Moser-Rectangle-Packing-Problem`**

Suggested description:

> Lean 4 formalization of equal-area square packings for sufficiently late tails of reciprocal rectangles.

Suggested topics: `lean4`, `mathlib`, `formal-verification`, `formalized-mathematics`,
`rectangle-packing`, `discrete-geometry`, `probability`.

## Publication scope

The published repository contains only the Lean formalization and supporting
files: proof sources, fixed dependency configurations, verification scripts,
current English documentation, and the GitHub Actions workflow.

Research drafts, manuscripts, experiments, results, old development notes,
historical audits, logs, generated audit files, local environments, and build
caches are excluded by `.gitignore`. Research and development material has been
moved to a local archive outside the repository.

This repository was initialized from scratch after deleting the previous Git
history. Its initial commit contains only the formalization and supporting
files. Publish this repository directly; there is no separate export repository.

## First push

The GitHub repository is
[`Meir-Moser-Rectangle-Packing-Problem`](https://github.com/jpppppppppppppppppppppppp/Meir-Moser-Rectangle-Packing-Problem).
Before publishing, review the current tree and commit:

```bash
git status --short
git log -1 --format=full
```

Commit messages are in English. The user is the primary author, and a
`Co-authored-by: Codex <codex@openai.com>` trailer records Codex's contribution.

For the requested GitHub account:

```bash
git remote add origin https://github.com/jpppppppppppppppppppppppp/Meir-Moser-Rectangle-Packing-Problem.git
git push -u origin main
```

If `origin` already exists, inspect `git remote -v` and use the correct remote
instead of adding a duplicate. No remote repository is created or pushed by
these documentation files.

## Automated verification

[The Lean workflow](../.github/workflows/lean.yml) runs on proof-related pushes
and pull requests and can also be started manually. It installs elan, obtains
the pinned Mathlib cache, runs the full verifier and harness tests, and uploads
run logs and generated audit files as artifacts. It does not require a personal
access token or repository write permission.

The workflow uses the official
[checkout](https://github.com/actions/checkout) and
[upload-artifact](https://github.com/actions/upload-artifact) actions. Review the
first hosted run after publishing; local validation does not establish that a
GitHub-hosted run has succeeded.

No license has been selected for this repository. The owner should choose and
add a license if reuse permissions are intended; dependency licenses remain
those of their respective projects.
