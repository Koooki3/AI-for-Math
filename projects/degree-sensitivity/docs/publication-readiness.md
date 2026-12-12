# Project A (`DegreeSensitivity`) — Publication Readiness, Platform Policies & Release Gates

- **Last Updated**: 2026-12-12 (Tier-13 — Publication & Release Workstream Initialized)
- **Frozen Private Baseline (Phase 0)**: `c0a32dbb4e7e39d2522da7d9c5274629aadd2a13` (Tier-12: `50/50` 3-kernel `M4` theorems, `69/69` tests) -> updated in Tier-13 (`52/52` 3-kernel `M4` theorems).
- **Authorization Boundary**: Strictly **PRIVATE LOCAL PREPARATION ONLY**. No public GitHub push, no visibility change, no GitHub Release, no Zenodo deposit, no arXiv upload, no Palomar registration, no journal submission, and no external `mathlib4` PR may be executed without explicit per-artifact, per-venue human approval.

---

## 1. Official Platform Policy Audit (Verified 2026-12-12)

| Platform / Policy | Official Source URL | Key Requirements & Applicability to Project A | Current Status | Blocking Items / Human Action Needed |
| :--- | :--- | :--- | :---: | :--- |
| **Palomar Registry** (`PalomarPolicy` & `PalomarTemplate`) | [palomar-registry.org/how-to-submit](https://palomar-registry.org/how-to-submit) · [PalomarPolicy/CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) · [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) | Public GitHub repo + fixed 40-char commit SHA; `lake comparator` passing with Lean default + independent kernels (`nanoda`, `con-ron`); standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), zero `sorryAx`, zero `Lean.ofReduceBool`/`native_decide`; **`Challenge.lean` <= 1,000 lines & <= 100 KiB** (recommended **<= 300 lines & <= 32 KiB**); ALL `.lean` files in repo must use Lean 4 `module` system and be `<= 10,000` lines; repo `<= 500 MiB`; valid `formalization.yaml` (upstream `mathlib-initiative/formalization.yaml` v0.4 schema); editorial check for mathematical significance, statement faithfulness, and truthful AI disclosure. Multiple Comparator configs in one repo are supported. DOI/published paper is NOT mandatory for original formal results. | **Local Dual-Config Candidate Ready** | Private -> Public GitHub snapshot (G6/G8); human audit of `Challenge.lean` faithfulness & `formalization.yaml` authorship/maintainers (G5). |
| **mathlib4** | [mathlib.org/contribute](https://mathlib.org/contribute/index.html) | Mandatory AI disclosure in PR description (`LLM-generated` label where applicable). Contributors MUST fully understand all AI-generated code, explain design decisions, and communicate in their own human words (NO LLM-generated comments/Zulip messages). Low-quality AI PRs risk summary closure or bans. No hard 150–300 line cap (guideline only). | **Local Candidate Patches Only** | Do NOT auto-submit PRs. Human author must review, understand, and discuss on Lean Zulip before any upstream PR (G5/G8). |
| **arXiv** | [info.arxiv.org/help/moderation](https://info.arxiv.org/help/moderation/index.html) | AI cannot be listed as an author; human authors take full individual responsibility. Significant generative-AI use must be disclosed. Strict "one-strike" moderation penalty (1-year ban) for unchecked LLM errors/hallucinated references. First-time submitters need institutional email + prior accepted paper in domain, OR personal endorsement from an established author. | **Manuscripts in Private RC** | Human full-proof & reference audit (G4/G5), endorsement check, author approval (G6/G8). |
| **Zenodo** | [support.zenodo.org (GenAI Policy)](https://support.zenodo.org/help/en-gb/13-policies/227) · [DOI Versioning](https://support.zenodo.org/help/en-gb/1-upload-deposit/97-what-is-doi-versioning) | Deposits MUST be grounded in real human-conducted research; AI is permitted as a tool, NOT as sole source of unreviewed research; AI cannot be listed as author/creator; substantive AI usage must be transparently disclosed. Provides Version DOI (cite for exact reproducibility) and Concept DOI (resolves to latest). GitHub auto-integration does NOT allow pre-reserving DOI; manual deposit supports pre-reservation. | **Archive Manifest Prepared** | Genuine human review & research accountability (G5); do NOT claim fabricated human review; manual deposit recommended if pre-reserved Version DOI is desired in papers (G8). |
| **NTU Research Integrity & GenAI Policy** | [ntu.edu.sg/research/resources/use-of-gai-in-research](https://www.ntu.edu.sg/research/resources/use-of-gai-in-research) | Disclose exact AI tool name, version, purpose, and implementation beyond grammar checking; AI cannot be listed as author/co-author/PI; human authors bear full legal & academic responsibility; follow stricter publisher/journal policy where applicable. | **Truthful `AI_DISCLOSURE.md` Drafted** | Human author review, institutional affiliation/authorship sign-off (G5/G6). |
| **Tao Optimization Constant 37a** | [teorth.github.io/optimizationproblems/constants/37a.html](https://teorth.github.io/optimizationproblems/constants/37a.html) · [CONTRIBUTING.md](https://github.com/teorth/optimizationproblems/blob/main/CONTRIBUTING.md) | Tracks $\log_3 6 \le C_{37} \le 2$. Updating the best lower bound requires $s(f) > \deg(f)^{\log_3 6}$ (note: proving $B_5 = 13$ does NOT update $C_{37}$; finding $B_5 = 14$ immediately gives $C_{37} \ge \log_5 14 \approx 1.639738$). Historical bounds/references may also be contributed per `CONTRIBUTING.md`. | **Bound Still OPEN** | Continue Track A ($B_5$) & Track B ($C_{37}$). |
| **Epoch FrontierMath Open Problems** | [epoch.ai/frontiermath/open-problems/degree-sensitivity-boolean](https://epoch.ai/frontiermath/open-problems/degree-sensitivity-boolean) | Requires an **explicit integer multilinear polynomial** $P : \{0,1\}^n \to \{0,1\}$ with **$1 < n \le 100$** and $s_0(P) > \deg(P)^{\log_3 6}$. Strictly stronger finite-dimension requirement than asymptotic exponent $\alpha > \log_3 6$. | **Still OPEN** | Tracked separately from asymptotic $C_{37}$ in Track B criteria. |
| **Candidate Journals** | *Discrete Analysis* ([discreteanalysisjournal.com/for-authors](https://discreteanalysisjournal.com/for-authors)) · *SIDMA* (SIAM AI policy) · *Theory of Computing* · *Computational Complexity* | *Discrete Analysis* is diamond open-access arXiv-overlay (requires arXiv posting first under CC-BY; zero APC). *SIDMA* follows SIAM ethics/AI rules (human authorship only, transparent disclosure). *Theory of Computing* & *Computational Complexity* are core Boolean-complexity venues requiring strict human accountability and original contributions. | **Target Mapping Ready** | Human editorial & originality sign-off (G3/G4/G5) before arXiv + journal submission (G8). |

---

## 2. Publication Release Gates (`G0` – `G8`)

| Gate | Requirement | Owner | Current Status | Evidence / Notes |
| :---: | :--- | :---: | :---: | :--- |
| **G0** | Mathematical statements frozen & premises explicit (FAC conditional, finite-catalog scope) | Agent prep + Human check | **PASS (Prepared)** | `paper-A/main.tex`, `paper-B/main.tex`, `Challenge.lean` (split configs). |
| **G1** | Machine proof verification (3 kernels, standard axioms, zero `sorry`/`native_decide`, exact cert replay) | Agent | **PASS** | `work/tier13-lean/mlda_3kernel_tier13.log` (`52/52` theorems) + public-candidate dual-config 3-kernel verification. |
| **G2** | Semantic correspondence audit (Paper <-> Lean statements & proofs) | Agent assist + Human check | **PASS (Agent Audited)** | `docs/paper-to-lean-correspondence.md`; P0/P1 proof gaps closed in Tier-13; OPB semantic bridge gap explicitly disclosed (`M2`). |
| **G3** | Originality & literature comparison (Wei, Towell, Eriksson, Kasami–Tokura) | Agent assist + Human check | **IN PROGRESS (Needs Human Sign-off)** | Explicit Contribution & Attribution Matrices added to both Paper A and Paper B. |
| **G4** | Academic significance & venue fit judgment | **Human Mandatory** | **PENDING HUMAN** | Recommended primary independent release: **Paper B (M4-Core or Full)**; Paper A frozen structural RC + ongoing $B_5$ attack. |
| **G5** | Human author accountability (full proof review, code comprehension, truthful disclosure) | **Human Mandatory** | **PENDING HUMAN** | Cannot be substituted by AI adversarial review. |
| **G6** | Rights, authorship, affiliation, license (`MIT`/`Apache-2.0` + `CC-BY-4.0`), public scope approval | **Human Mandatory** | **PENDING HUMAN** | Confirm author name(s), ORCID, NTU affiliation/disclosure wording, and license choice. |
| **G7** | Sanitized local public-candidate snapshot & preflight checks (zero private paths/logs/history) | Agent | **PASS (Local Snapshot Built)** | `D:/codex/projects/DegreeSensitivity-release-candidate` verified by automated hygiene & 3-kernel preflight. |
| **G8** | Actual external release (GitHub Public, Zenodo DOI, arXiv, Palomar, Journal, `mathlib4` PR) | **Human Explicit Per-Channel Approval** | **LOCKED (NOT EXECUTED)** | Zero external actions performed. |

---

## 3. Truthful Human vs. AI Activity & Verification Ledger

To comply strictly with NTU, Zenodo, arXiv, and Palomar transparency policies, we record actual roles without fabricating unperformed human review:

- **Human Researcher Contributions (Completed to Date)**:
  - Defined the overarching research program (AI-driven, formally verified, reproducible original mathematics research), selected Project A (`DegreeSensitivity` / Kushilevitz bound) from candidate open problems, authorized compute clusters (MLDA/ROSE/Colab), established strict privacy & non-publication boundaries, directed tier-by-tier strategic pivots (e.g., prioritizing $B_5 = 13/14$, separating Paper A/B, initiating parallel Research + Publication Readiness), and supplied iterative third-party expert mathematical audits.
- **AI / Autonomous Agent Contributions (Completed to Date)**:
  - Computational exploration, LP/MILP/PB dual discovery, combinatorial/topological proof construction, Lean 4 formalization (`52` exported theorems across `23` modules), Palomar 3-kernel verification orchestration, LaTeX manuscript drafting/revision, regression test engineering, and local release-candidate packaging.
- **Independent Machine Verification Completed**:
  - Lean `v4.35.0-rc2` default kernel, `nanoda`, and `con-ron` via Palomar `lake comparator` on all `52` exported theorems (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`).
  - `VeriPB 3.0.2` independent proof checking on `746` Track A PB proofs and `74` Track B $D=5$ cubic-$\Delta$ PB proofs (`M2`; OPB-to-Lean semantic bridge remains unformalized).
  - Arbitrary-precision Python `int`/`Fraction` verification of all exact cleared duals (`D=6`, `D=8`, `D=12`, Orbit `#41`) and regression tests.
- **Human Review NOT Yet Completed (Must Occur Before G5/G8)**:
  - Line-by-line human mathematical refereeing of Paper A (22+ pages) and Paper B (19+ pages) prose proofs and reference citations.
  - Human line-by-line inspection of the split `Challenge.lean` files for statement faithfulness against the natural-language theorems.
  - Human authorship, affiliation, license, and per-venue release authorization.

---

## 4. Recommended Release Roadmap (Phases 0–9)

| Phase | Milestone | Deliverable / Action | Status |
| :---: | :--- | :--- | :---: |
| **Phase 0** | Freeze Tier-12 private baseline | Commit `c0a32dbb4e7e39d2522da7d9c5274629aadd2a13` | **DONE** |
| **Phase 1** | Independent Paper A & Paper B private RCs | Paper B (Full + M4-Core decoupling note) & Paper A (P0/P1 proofs expanded, attribution matrices added) | **IN PROGRESS (Tier-13)** |
| **Phase 2** | Human mathematical review & originality verification | Human author inspects proofs, `Challenge.lean`, and literature matrix | **PENDING HUMAN** |
| **Phase 3** | Build sanitized local public-candidate repository | `D:/codex/projects/DegreeSensitivity-release-candidate` (shared core + split Palomar `degree-five/` & `weighted-composition/`) | **IN PROGRESS (Tier-13)** |
| **Phase 4** | Execute automated release preflight audit | Zero private paths/accounts/history, Palomar size/module checks, 3-kernel verification of BOTH split configs | **IN PROGRESS (Tier-13)** |
| **Phase 5** | Authorized GitHub public snapshot & tag | Publish clean repo `Koooki3/DegreeSensitivity` (ONLY after G5/G6/G8) | **LOCKED** |
| **Phase 6** | Zenodo archive (Version DOI) & arXiv preprint | Deposit PB/dual artifacts + post Paper B (then Paper A) under CC-BY | **LOCKED** |
| **Phase 7** | Palomar Registry submission | Register `formalizations/degree-five/` & `formalizations/weighted-composition/` from fixed public SHA | **LOCKED** |
| **Phase 8** | Formal journal submission | Paper B -> *Discrete Analysis* / *SIDMA* / *Theory of Computing*; Paper A -> *Discrete Analysis* / *Computational Complexity* | **LOCKED** |
| **Phase 9** | Selective `mathlib4` PRs & bound updates | Human-led Zulip discussion & PRs for Möbius layer identity / constant-weight affine subspace lemma | **LOCKED** |
