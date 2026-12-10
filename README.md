# AI for Math — Mathematical Research Infrastructure (MRI) & Autonomous Research Workspace

> **Positioning**: Independent AI-driven, formally verified, reproducible original mathematics research workspace integrating **Engineering-Infrastructure (EI)**, **Research-Infrastructure (RI v0.5.4)**, and **Autoresearch**.
> **Baseline Date**: 2026-12-10
> **Publication Policy**: Strictly private local research workspace. No public push, preprint submission, or external disclosure without explicit human authorization.

## Architecture (Project-Level EI + RI + Autoresearch -> MRI)

| Layer | Implementation | Responsibility |
|---|---|---|
| **EI** | `.ewk.json`, `AGENTS.md` (<=128B), `ewk.py`, `lifecycle.py`, `ruff`, `pytest` | Git lifecycle, diff/secret/path hygiene, commit-bound engineering evidence |
| **RI** | `ri` (`0.5.4.dev0` @ `3104d95c`) via `mri/governance.py` | Questions, competing hypotheses, frozen protocols & metric contracts, propositions, counterexamples, DB-free `SCORE_REPLAY_VERIFIED` packages |
| **Autoresearch** | `mri/autoresearch_loop.py` (`results.tsv` 5-column contract) | Fixed-budget hypothesis-search-verify-keep/discard iteration over constructions & dual bounds |
| **MRI Math Gates** | `mri/certificates.py`, `mri/lean_gate.py` | Independent exact integer/rational certificate verification (zero floating-point trust) + Lean 4 axiom/sorry/Comparator audit |

## Active Research Portfolio (Registered 2026-12-10)

| Track | Project | Resource Share | Status |
|---|---|---|---|
| **Project A (Primary)** | [`projects/degree-sensitivity`](projects/degree-sensitivity/README.md) — Sensitivity vs. Real Polynomial Degree (Kushilevitz Barrier & Low-Degree Sharp Bounds) | 45% | `IN_PROGRESS` (Active First Target) |
| **Project B** | `OptimalSignMatrices` — Asymptotically Optimal Approximate Hadamard Matrices (Tao Constant #23b) | 30% | `PLANNED` (Queued after Project A paradigm established) |
| **Project C** | `RankThreeDavenport` — Rank-3 Davenport Constant Structural Identities (Tao Constant #53a) | 25% | `PLANNED` (Queued) |
| **Backup Agenda** | `EFX Conjecture`, `Rational Diophantine Septuple`, `Conway 99-Graph` | 0% (Standby) | `PLANNED` |

## Key Documents

- [Expert Project Proposal Registry](docs/00-expert-proposal-registry.md)
- [AI for Math Local Research Paradigm & Project-Level EI/RI Update](docs/01-mri-paradigm-and-ei-ri-update.md)
- [Research Agenda & Competing Hypothesis Graph](docs/02-research-agenda-and-hypotheses.md)
- [Compute & Formal Verification Toolchain Audit](docs/03-compute-and-formal-toolchain.md)
