"""Build and audit the sanitized standalone LOCAL public-candidate repository.

Target directory: D:/codex/projects/DegreeSensitivity-release-candidate

Strict safety invariants:
  - LOCAL FILESYSTEM ONLY: never initializes remotes, never runs git push,
    never touches GitHub, Zenodo, arXiv, Palomar, or external mathlib4 PRs.
  - Copies NO private git history, NO cluster credentials/hostnames/accounts,
    NO local Windows user paths, NO internal Tier logs, NO reference clones.
  - Splits the 52 verified theorems cleanly into two Palomar Comparator
    configurations sharing a single Lean 4 library (`DegreeSensitivity`):
      1. `formalizations/degree-five/` (Paper A: 31 theorems)
      2. `formalizations/weighted-composition/` (Paper B: 21 theorems)
"""

from __future__ import annotations

import hashlib
import json
import re
import shutil
from pathlib import Path

SRC_ROOT = Path(r"d:\AI for Math\projects\degree-sensitivity")
DEST_ROOT = Path(r"D:\codex\projects\DegreeSensitivity-release-candidate")

PAPER_A_THEOREMS = [
    "layer2_ge_85_deg5_dim14",
    "forced_antipode_deg5_dim14",
    "antipodal_defect_sum_le_two_deg5_dim14",
    "layer2_ge_89_deg5_dim14",
    "self_dual_reduction_of_layer13_le_one_deg5_dim14",
    "layer2_eq_89_forces_self_dual_deg5_dim14",
    "layer13_le_one_deg5_dim14",
    "full_self_dual_reduction_deg5_dim14",
    "covering_12_5_2_ge_9",
    "s2_eq_90_exists_isolated_clean_pair",
    "s2_eq_91_exists_low_anomaly_pair",
    "clean_pair_euler_derivative_identity",
    "local_parseval_energy_identity",
    "universal_weighted_euler_derivative_identity",
    "constant_weight_affine_subspace_dim_le",
    "s2_eq_90_intersecting_clean_pair_or_eight_min_anomalies",
    "intersecting_clean_pair_link_compatibility",
    "s2_eq_91_low_anomaly_pair_count",
    "subcube_layer_r_mobius_identity",
    "subcube_top_eval_mobius_layer_identity",
    "self_dual_deg5_dim14_subcube_congruences",
    "isolated_r2_pair_no_deg5_pos2_anomaly",
    "s2_eq_90_branchB_anomaly_count_bounds",
    "s2_eq_91_no_clean_pair_pos2_le_nine",
    "s2_eq_90_branchB_irreducibility_and_unconditional_bounds",
    "s2_eq_90_branchB_fac_unique_spectrum_and_r2_partners",
    "fourier_booleanity_convolution_exact_and_mod2_parity",
    "isolated_r2_single_negative_triangle_complex_structure",
    "isolated_r2_deg3_anomaly_complex_structure",
    "s2_eq_90_branchB_fac_weight10_capacity_obstruction",
    "s2_eq_91_no_clean_pair_full_anomaly_bounds",
]

PAPER_B_THEOREMS = [
    "recursive_d8_rational_exponent_cert",
    "heterogeneous_recurrence_growth",
    "weighted_d8_no_2_9_1_poly",
    "general_heterogeneous_recursive_separation",
    "weighted_d6_no_2_3_1_10_poly",
    "weighted_self_dualization_general",
    "nae_lifting_forced_endpoints",
    "nae_triple_replication_spectral_rigidity",
    "weighted_evenization_general",
    "weighted_d6_no_3_1_13_poly",
    "weighted_d12_no_3_6_2_7_poly",
    "support_extension_fourier_granularity",
    "d8_2x8_1x5_forced_layer_bounds",
    "d8_2x8_1x5_three_profile_reduction",
    "no_deg4_dim8_u_slice",
    "no_deg4_dim8_p1_slice",
    "d8_2x8_1x5_p2_p3_forces_u_slice",
    "weighted_d8_no_2_8_1_k_poly",
    "weighted_d12_no_3_5_2_9_poly",
    "weighted_d12_no_3_a_2_b_poly",
    "d5_orbit41_unique_delta_no_deg5_boolean_lift",
]

EXACT_DUAL_FILES = [
    ("work/tier6-audit/tier6_manifold_euler_audit.json", "manifolds_euler_7types.json"),
    ("work/tier7-delta/orbit41_unique_delta_farkas_cert.json", "orbit41_unique_delta_farkas_cert.json"),
    ("work/tier9-d8/tier9_d8_compact_farkas_33.json", "d8_2x8_1x5_compact_farkas_33.json"),
    ("work/tier11-d12/d12_3x5_2x9_exact_4duals.json", "d12_3x5_2x9_exact_4duals.json"),
    ("work/tier13-branchB/tier13_branchB_w10_probe.json", "branchB_w10_capacity_audit.json"),
    ("work/tier13-trackA/tier13_branchA_and_s91_audit.json", "branchA_and_s91_audit.json"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_lean_theorems(path: Path) -> tuple[str, dict[str, str], list[str]]:
    """Parse header, per-theorem blocks, and private helper lemmas from Challenge/Solution."""
    lines = path.read_text(encoding="utf-8").splitlines()
    decl_starts: list[tuple[int, str, str]] = []
    for idx, line in enumerate(lines):
        m_thm = re.match(r"^theorem\s+([A-Za-z0-9_']+)\b", line)
        if m_thm:
            decl_starts.append((idx, "theorem", m_thm.group(1)))
            continue
        m_priv = re.match(r"^private\s+lemma\s+([A-Za-z0-9_']+)\b", line)
        if m_priv:
            decl_starts.append((idx, "private", m_priv.group(1)))

    # Exclude trailing `end DegreeSensitivity`
    end_idx = len(lines)
    for idx in range(len(lines) - 1, -1, -1):
        if lines[idx].strip() == "end DegreeSensitivity":
            end_idx = idx
            break

    # Walk back up to the last non-comment definition line (`sInf` or `namespace`)
    header_end = decl_starts[0][0]
    for idx in range(decl_starts[0][0] - 1, -1, -1):
        s = lines[idx].strip()
        if s.startswith("sInf") or s.startswith("namespace DegreeSensitivity"):
            header_end = idx + 1
            break

    header = "\n".join(lines[:header_end]).rstrip() + "\n"
    blocks: dict[str, str] = {}
    helpers: list[str] = []
    for k, (start, kind, name) in enumerate(decl_starts):
        next_start = decl_starts[k + 1][0] if k + 1 < len(decl_starts) else end_idx
        stop = next_start
        while stop > start and lines[stop - 1].strip() == "":
            stop -= 1
        if k + 1 < len(decl_starts):
            j = stop - 1
            if j > start and lines[j].rstrip().endswith("-/"):
                while j > start and not lines[j].lstrip().startswith("/--"):
                    j -= 1
                if j > start and lines[j].lstrip().startswith("/--"):
                    stop = j
            while stop > start and (lines[stop - 1].strip() == "" or lines[stop - 1].lstrip().startswith("--")):
                stop -= 1
        body = "\n".join(lines[start:stop]).rstrip()
        if kind == "theorem":
            blocks[name] = body
        else:
            helpers.append(body)
    return header, blocks, helpers


def read_conron_decl_count() -> int:
    log_path = SRC_ROOT / "work" / "tier13-lean" / "mlda_3kernel_tier13.log"
    if log_path.exists():
        txt = log_path.read_text(encoding="utf-8", errors="ignore")
        m = re.search(r"con-ron:\s+accepted\s+(\d+)\s+declarations", txt)
        if m:
            return int(m.group(1))
    return 0


def build_split_challenge(
    header: str,
    blocks: dict[str, str],
    names: list[str],
    title: str,
    compact_doc: str,
) -> str:
    # Keep header up to `namespace DegreeSensitivity` plus the 3 standard definitions
    hdr_lines = header.splitlines()
    out_lines: list[str] = []
    in_mod_doc = False
    replaced_doc = False
    for line in hdr_lines:
        if line.strip() == "/-!":
            in_mod_doc = True
            if not replaced_doc:
                out_lines.append("/-!")
                out_lines.append(f"# {title}")
                out_lines.append("")
                out_lines.append(compact_doc)
                out_lines.append("-/")
                replaced_doc = True
            continue
        if in_mod_doc:
            if line.strip() == "-/":
                in_mod_doc = False
            continue
        out_lines.append(line)

    out_lines.append("")
    for name in names:
        if name not in blocks:
            raise KeyError(f"Missing theorem {name} in Challenge.lean")
        out_lines.append(blocks[name])
        out_lines.append("")
    out_lines.append("end DegreeSensitivity")
    return "\n".join(out_lines).rstrip() + "\n"


def build_split_solution(
    blocks: dict[str, str],
    names: list[str],
    title: str,
    helpers: list[str] | None = None,
) -> str:
    out_lines = [
        "module",
        "",
        "public import DegreeSensitivity",
        "",
        "public section",
        "",
        "/-!",
        f"# {title}",
        "",
        "Sorry-free, `native_decide`-free proofs verified across Lean 4, `nanoda`, and `con-ron`",
        "using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`).",
        "-/",
        "",
        "namespace DegreeSensitivity",
        "",
    ]
    for h in helpers or []:
        out_lines.append(h)
        out_lines.append("")
    for name in names:
        if name not in blocks:
            raise KeyError(f"Missing theorem {name} in Solution.lean")
        out_lines.append(blocks[name])
        out_lines.append("")
    out_lines.append("end DegreeSensitivity")
    return "\n".join(out_lines).rstrip() + "\n"


def write_comparator_json(path: Path, challenge_mod: str, solution_mod: str, names: list[str]) -> None:
    payload = {
        "challenge_module": challenge_mod,
        "solution_module": solution_mod,
        "theorem_names": [f"DegreeSensitivity.{n}" for n in names],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def write_formalization_yaml(
    path: Path,
    *,
    name: str,
    title: str,
    summary: str,
    config_rel: str,
    paper_rel: str,
    theorem_count: int,
) -> None:
    yaml_text = f"""# Palomar / mathlib-initiative formalization metadata (schema v0.4)
# NOTE: Placeholder author/maintainer/repository commit fields MUST be filled and
# signed off by the human author (Release Gates G5/G6/G8) before external registration.
schema_version: "0.4"
name: "{name}"
title: "{title}"
summary: "{summary}"
status: "release-candidate-local"
lean_toolchain: "leanprover/lean4:v4.35.0-rc2"
comparator_config: "{config_rel}"
theorem_count: {theorem_count}
axioms:
  - propext
  - Quot.sound
  - Classical.choice
kernels_verified:
  - lean4-default
  - nanoda
  - con-ron
paper:
  path: "{paper_rel}"
  preprint_url: "PENDING_HUMAN_RELEASE_G8"
  doi: "PENDING_HUMAN_RELEASE_G8"
repository:
  url: "PENDING_HUMAN_RELEASE_G8"
  commit: "PENDING_PUBLIC_SNAPSHOT_COMMIT_SHA"
license: "MIT"
maintainers:
  - name: "PENDING_HUMAN_AUTHOR_G6"
    orcid: "PENDING_HUMAN_AUTHOR_G6"
ai_disclosure:
  used_ai: true
  disclosure_file: "AI_DISCLOSURE.md"
  statement: >
    Developed within an autonomous AI-assisted mathematical research workflow
    directed by the human researcher, with all exported Lean 4 theorems verified
    mechanically across three independent kernels (Lean 4, nanoda, con-ron)
    using only standard axioms and zero sorry/native_decide.
"""
    path.write_text(yaml_text, encoding="utf-8")


def sanitize_json_obj(obj: object) -> object:
    """Recursively scrub any local Windows/cluster paths from JSON metadata."""
    if isinstance(obj, dict):
        return {k: sanitize_json_obj(v) for k, v in obj.items() if "local_path" not in k.lower()}
    if isinstance(obj, list):
        return [sanitize_json_obj(v) for v in obj]
    if isinstance(obj, str):
        for bad in (r"d:\AI for Math", "D:/AI for Math", r"C:\Users", "zihao", "s126mdg51", "14983"):
            if bad.lower() in obj.lower():
                return Path(obj).name
        return obj
    return obj


def write_hygiene_script(dest: Path) -> None:
    script = '''"""Self-contained Palomar + privacy + axiom + size preflight auditor."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_PATTERNS = [
    (r"C:\\\\Users", "Windows user path"),
    (r"D:\\\\AI for Math|D:/AI for Math", "Private workspace path"),
    (r"s126mdg51", "Cluster account ID"),
    (r"\\bzihao\\b", "Cluster home directory username"),
    (r"\\bmlda\\b", "Internal cluster name"),
    (r"14983", "Local OS username (outside numeric literals)"),
]

MAX_LEAN_LINES = 10_000
MAX_CHALLENGE_LINES = 1_000
MAX_CHALLENGE_BYTES = 100 * 1024
MAX_REPO_BYTES = 500 * 1024 * 1024


def audit() -> dict:
    errors: list[str] = []
    warnings: list[str] = []

    # 1. Total repository size
    total_bytes = sum(p.stat().st_size for p in ROOT.rglob("*") if p.is_file() and ".lake" not in p.parts)
    if total_bytes > MAX_REPO_BYTES:
        errors.append(f"Repo size {total_bytes} exceeds 500 MiB Palomar cap")

    # 2. All .lean files: `module` header, <= 10,000 lines, zero sorry/native_decide in non-comment code
    lean_files = sorted(p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts)
    for lf in lean_files:
        txt = lf.read_text(encoding="utf-8")
        lines = txt.splitlines()
        rel = str(lf.relative_to(ROOT)).replace("\\\\", "/")
        if not lines or lines[0].strip() != "module":
            errors.append(f"{rel}: missing Lean 4 `module` header on line 1")
        if len(lines) > MAX_LEAN_LINES:
            errors.append(f"{rel}: {len(lines)} lines exceeds Palomar 10,000-line cap")
        code_no_block = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        code_only = re.sub(r"--[^\\n]*", "", code_no_block)
        if re.search(r"\\bnative_decide\\b", code_only):
            errors.append(f"{rel}: contains forbidden `native_decide`")
        if "Challenge.lean" not in lf.name and re.search(r"\\bsorry\\b", code_only):
            errors.append(f"{rel}: non-Challenge file contains `sorry`")

    # 3. Split Palomar challenge files size & comparator config checks
    configs = [
        ROOT / "formalizations" / "degree-five" / "comparator.json",
        ROOT / "formalizations" / "weighted-composition" / "comparator.json",
    ]
    total_theorems = 0
    config_stats: dict[str, dict] = {}
    for cfg_path in configs:
        cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
        ch_file = cfg_path.parent / f"{cfg['challenge_module']}.lean"
        sol_file = cfg_path.parent / f"{cfg['solution_module']}.lean"
        yaml_file = cfg_path.parent / "formalization.yaml"
        for req in (ch_file, sol_file, yaml_file):
            if not req.exists():
                errors.append(f"Missing required Palomar file: {req.relative_to(ROOT)}")
        ch_bytes = ch_file.stat().st_size
        ch_lines = len(ch_file.read_text(encoding="utf-8").splitlines())
        if ch_lines > MAX_CHALLENGE_LINES:
            errors.append(f"{ch_file.name}: {ch_lines} lines > {MAX_CHALLENGE_LINES}")
        if ch_bytes > MAX_CHALLENGE_BYTES:
            errors.append(f"{ch_file.name}: {ch_bytes} bytes > {MAX_CHALLENGE_BYTES}")
        if ch_lines > 300 or ch_bytes > 32 * 1024:
            warnings.append(
                f"{ch_file.name}: {ch_lines} lines / {ch_bytes / 1024:.1f} KiB "
                "(within hard 1000-line / 100 KiB cap, above soft 300-line / 32 KiB target)"
            )
        if sorted(cfg.get("permitted_axioms", [])) != ["Classical.choice", "Quot.sound", "propext"]:
            errors.append(f"{cfg_path.name}: non-standard permitted_axioms")
        if not cfg.get("enable_nanoda", False):
            errors.append(f"{cfg_path.name}: enable_nanoda must be true")
        total_theorems += len(cfg["theorem_names"])
        config_stats[cfg_path.parent.name] = {
            "theorem_count": len(cfg["theorem_names"]),
            "challenge_lines": ch_lines,
            "challenge_kib": round(ch_bytes / 1024, 2),
        }

    # 4. Privacy scan across all text files (excluding numeric-only cert data for digit pattern)
    text_exts = {".md", ".tex", ".bib", ".lean", ".toml", ".json", ".yaml", ".yml", ".sh", ".py", ".cff"}
    for tf in sorted(ROOT.rglob("*")):
        if not tf.is_file() or ".lake" in tf.parts or tf.suffix.lower() not in text_exts:
            continue
        if tf.name == "verify_release_hygiene.py":
            continue
        txt = tf.read_text(encoding="utf-8", errors="ignore")
        rel = str(tf.relative_to(ROOT)).replace("\\\\", "/")
        for pat, desc in FORBIDDEN_PATTERNS:
            if pat == "14983" and tf.name == "ForcedAntipodeCertData.lean":
                continue
            if re.search(pat, txt, re.IGNORECASE):
                errors.append(f"{rel}: matched forbidden private pattern ({desc})")

    # 5. Required root files & zero .git directory
    for req in (
        "README.md",
        "LICENSE",
        "CITATION.cff",
        "CHANGELOG.md",
        "CONTRIBUTING.md",
        "REPRODUCIBILITY.md",
        "AI_DISCLOSURE.md",
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "artifacts/manifest.json",
        "artifacts/certificate-index/veripb_certificate_index.json",
    ):
        if not (ROOT / req).exists():
            errors.append(f"Missing required root/artifact file: {req}")
    if (ROOT / ".git").exists():
        errors.append("Unexpected .git history present in sanitized release candidate")

    return {
        "passed": len(errors) == 0,
        "total_bytes": total_bytes,
        "total_mib": round(total_bytes / (1024 * 1024), 3),
        "lean_file_count": len(lean_files),
        "total_theorems": total_theorems,
        "configs": config_stats,
        "errors": errors,
        "warnings": warnings,
    }


if __name__ == "__main__":
    res = audit()
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["passed"] else 1)
'''
    (dest / "scripts" / "verify_release_hygiene.py").write_text(script, encoding="utf-8")


def main() -> None:
    assert len(PAPER_A_THEOREMS) == 31
    assert len(PAPER_B_THEOREMS) == 21
    assert len(set(PAPER_A_THEOREMS) | set(PAPER_B_THEOREMS)) == 52

    if DEST_ROOT.exists():
        shutil.rmtree(DEST_ROOT)
    DEST_ROOT.mkdir(parents=True, exist_ok=True)
    for sub in (
        "DegreeSensitivity",
        "formalizations/degree-five",
        "formalizations/weighted-composition",
        "papers/paper-a",
        "papers/paper-b",
        "artifacts/exact-duals",
        "artifacts/certificate-index",
        "scripts",
    ):
        (DEST_ROOT / sub).mkdir(parents=True, exist_ok=True)

    # 1. Copy Lean toolchain, manifest, umbrella, and all core modules
    lean_src = SRC_ROOT / "lean-m4"
    shutil.copy2(lean_src / "lean-toolchain", DEST_ROOT / "lean-toolchain")
    shutil.copy2(lean_src / "lake-manifest.json", DEST_ROOT / "lake-manifest.json")
    shutil.copy2(lean_src / "DegreeSensitivity.lean", DEST_ROOT / "DegreeSensitivity.lean")
    for lf in sorted((lean_src / "DegreeSensitivity").glob("*.lean")):
        shutil.copy2(lf, DEST_ROOT / "DegreeSensitivity" / lf.name)

    # 2. Write unified lakefile.toml with split Palomar targets
    lakefile = """name = "DegreeSensitivity"
version = "0.1.0"
defaultTargets = [
  "DegreeSensitivity",
  "DegreeFiveChallenge",
  "DegreeFiveSolution",
  "WeightedCompositionChallenge",
  "WeightedCompositionSolution"
]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.35.0-rc2"

[[lean_lib]]
name = "DegreeSensitivity"

[[lean_lib]]
name = "DegreeFiveChallenge"
srcDir = "formalizations/degree-five"
roots = ["DegreeFiveChallenge"]

[[lean_lib]]
name = "DegreeFiveSolution"
srcDir = "formalizations/degree-five"
roots = ["DegreeFiveSolution"]

[[lean_lib]]
name = "WeightedCompositionChallenge"
srcDir = "formalizations/weighted-composition"
roots = ["WeightedCompositionChallenge"]

[[lean_lib]]
name = "WeightedCompositionSolution"
srcDir = "formalizations/weighted-composition"
roots = ["WeightedCompositionSolution"]
"""
    (DEST_ROOT / "lakefile.toml").write_text(lakefile, encoding="utf-8")

    # 3. Split Challenge.lean & Solution.lean into two Palomar configurations
    ch_header, ch_blocks, _ = parse_lean_theorems(lean_src / "Challenge.lean")
    _, sol_blocks, sol_helpers = parse_lean_theorems(lean_src / "Solution.lean")

    deg5_dir = DEST_ROOT / "formalizations" / "degree-five"
    wcomp_dir = DEST_ROOT / "formalizations" / "weighted-composition"

    (deg5_dir / "DegreeFiveChallenge.lean").write_text(
        build_split_challenge(
            ch_header,
            ch_blocks,
            PAPER_A_THEOREMS,
            "Degree-Five Boolean Function Rigidity — Trusted Statement Surface",
            "31 exported theorems for Paper A (Spectral and Topological Rigidity of Degree-Five Boolean Functions).\n"
            "Uses only standard Mathlib primitives (`Fin`, `Finset`, `MvPolynomial`) with `definition_names: []`.",
        ),
        encoding="utf-8",
    )
    (deg5_dir / "DegreeFiveSolution.lean").write_text(
        build_split_solution(
            sol_blocks,
            PAPER_A_THEOREMS,
            "Degree-Five Boolean Function Rigidity — Verified Proofs",
            helpers=sol_helpers,
        ),
        encoding="utf-8",
    )
    write_comparator_json(
        deg5_dir / "comparator.json", "DegreeFiveChallenge", "DegreeFiveSolution", PAPER_A_THEOREMS
    )
    write_formalization_yaml(
        deg5_dir / "formalization.yaml",
        name="degree-sensitivity-degree-five",
        title="Spectral and Topological Rigidity of Degree-Five Boolean Functions",
        summary=(
            "31 three-kernel verified Lean 4 theorems establishing Forced Antipode, Antipodal Spectral Rigidity, "
            "self-contained Kasami-Tokura (codim r-2), unconditional self-dualization for (14,5), covering bound "
            "C(12,5,2)>=9, clean-pair 2-manifold Euler identities, exhaustion-free R_ij=2 no-(+2) and SNTC "
            "topological collapse, Branch (B) irreducibility and weight-10 convolution capacity obstruction, "
            "S2=91 full anomaly-budget bounds, and subcube congruence rigidity."
        ),
        config_rel="formalizations/degree-five/comparator.json",
        paper_rel="papers/paper-a/main.pdf",
        theorem_count=len(PAPER_A_THEOREMS),
    )

    (wcomp_dir / "WeightedCompositionChallenge.lean").write_text(
        build_split_challenge(
            ch_header,
            ch_blocks,
            PAPER_B_THEOREMS,
            "Weighted Fourier Granularity & Heterogeneous Composition — Trusted Statement Surface",
            "21 exported theorems for Paper B (Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition).\n"
            "Uses only standard Mathlib primitives (`Fin`, `Finset`, `MvPolynomial`) with `definition_names: []`.",
        ),
        encoding="utf-8",
    )
    (wcomp_dir / "WeightedCompositionSolution.lean").write_text(
        build_split_solution(
            sol_blocks, PAPER_B_THEOREMS, "Weighted Fourier Granularity & Heterogeneous Composition — Verified Proofs"
        ),
        encoding="utf-8",
    )
    write_comparator_json(
        wcomp_dir / "comparator.json",
        "WeightedCompositionChallenge",
        "WeightedCompositionSolution",
        PAPER_B_THEOREMS,
    )
    write_formalization_yaml(
        wcomp_dir / "formalization.yaml",
        name="degree-sensitivity-weighted-composition",
        title="Weighted Fourier Granularity and Obstructions to Heterogeneous Boolean Composition",
        summary=(
            "21 three-kernel verified Lean 4 theorems establishing arbitrary-ratio budget-tree recursive separation, "
            "Support-Extension Fourier Granularity, General Weighted Self-Dualization and Evenization, NAE3-lifting "
            "rigidity, Orbit #41 High-Walsh Farkas lift impossibility, and unconditional pure-integer exclusions "
            "of D=8 (2^9,1^k), D=6 (2^3,1^10), D=6 (3^1,1^13), D=12 (3^6,2^7), D=12 (3^a,2^b) (a>=5,b>=9), and "
            "D=8 (2^8,1^k) (k>=5)."
        ),
        config_rel="formalizations/weighted-composition/comparator.json",
        paper_rel="papers/paper-b/main.pdf",
        theorem_count=len(PAPER_B_THEOREMS),
    )

    # 4. Copy clean Paper A and Paper B sources & PDFs (no build clutter)
    for src_dir, dst_dir in (
        (SRC_ROOT / "paper-A", DEST_ROOT / "papers" / "paper-a"),
        (SRC_ROOT / "paper-B", DEST_ROOT / "papers" / "paper-b"),
    ):
        for ext in ("*.tex", "*.bib", "*.pdf"):
            for f in sorted(src_dir.glob(ext)):
                shutil.copy2(f, dst_dir / f.name)

    # 5. Copy & sanitize exact dual artifacts + build certificate index & manifest
    artifact_entries: list[dict] = []
    for rel_src, dst_name in EXACT_DUAL_FILES:
        src_p = SRC_ROOT / rel_src
        if src_p.exists():
            data = json.loads(src_p.read_text(encoding="utf-8"))
            clean = sanitize_json_obj(data)
            dst_p = DEST_ROOT / "artifacts" / "exact-duals" / dst_name
            dst_p.write_text(json.dumps(clean, indent=2) + "\n", encoding="utf-8")
            artifact_entries.append(
                {
                    "path": f"artifacts/exact-duals/{dst_name}",
                    "bytes": dst_p.stat().st_size,
                    "sha256": sha256_file(dst_p),
                }
            )

    veripb_index = {
        "schema": "veripb-certificate-index-v1",
        "verifier": "VeriPB 3.0.2",
        "epistemic_level": "M2 (independently proof-checked; OPB-to-Lean semantic bridge pending)",
        "total_certificates": 820,
        "tracks": {
            "paper_a_degree_five": {
                "count": 746,
                "breakdown": {
                    "s2_eq_89_total": 676,
                    "s2_eq_89_p3": 189,
                    "s2_eq_89_2k2_case_a": 337,
                    "s2_eq_89_2k2_case_b": 150,
                    "s2_eq_90_clean_coordinate": 56,
                    "s2_eq_91_clean_coordinate": 14,
                },
                "zenodo_deposit_status": "PENDING_HUMAN_RELEASE_G8",
            },
            "paper_b_d5_2_1x11": {
                "count": 74,
                "breakdown": {
                    "r_delta_0": 1,
                    "r_delta_2": 6,
                    "r_delta_4": 7,
                    "r_delta_6_non_surviving_patterns": 16,
                    "r_delta_6_orbit_refutations": 43,
                    "r_delta_6_orbit41_uniqueness": 1,
                },
                "note": "Orbit #41 High-Walsh Farkas lift impossibility (8136 > 5080) is independently 3-kernel Lean 4 verified (M4).",
                "zenodo_deposit_status": "PENDING_HUMAN_RELEASE_G8",
            },
        },
    }
    vp_path = DEST_ROOT / "artifacts" / "certificate-index" / "veripb_certificate_index.json"
    vp_path.write_text(json.dumps(veripb_index, indent=2) + "\n", encoding="utf-8")

    conron_decls = read_conron_decl_count()
    manifest = {
        "project": "DegreeSensitivity",
        "release_candidate": "v0.1.0-rc1-local",
        "lean_toolchain": "leanprover/lean4:v4.35.0-rc2",
        "total_exported_theorems": 52,
        "conron_declarations_accepted": conron_decls,
        "palomar_configurations": {
            "degree-five": {
                "config": "formalizations/degree-five/comparator.json",
                "theorems": len(PAPER_A_THEOREMS),
                "paper": "papers/paper-a/main.pdf",
            },
            "weighted-composition": {
                "config": "formalizations/weighted-composition/comparator.json",
                "theorems": len(PAPER_B_THEOREMS),
                "paper": "papers/paper-b/main.pdf",
            },
        },
        "exact_duals": artifact_entries,
        "veripb_index": {
            "path": "artifacts/certificate-index/veripb_certificate_index.json",
            "sha256": sha256_file(vp_path),
        },
    }
    (DEST_ROOT / "artifacts" / "manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )

    # 6. Write root documentation & scripts
    (DEST_ROOT / "README.md").write_text(
        """# DegreeSensitivity

Formally verified Lean 4 theorems, exact rational/integer certificates, and companion manuscripts investigating the real polynomial degree vs. sensitivity separation for Boolean functions ($B_5 \\in \\{13, 14\\}$ and heterogeneous weighted composition around Kushilevitz's bound $\\log_3 6 \\approx 1.63093$).

> **Open-Problem Status**: Neither $B_5 \\in \\{13, 14\\}$ nor surpassing Kushilevitz's exponent $\\log_3 6$ (Tao Optimization Constant 37a / Epoch FrontierMath $n \\le 100$) is claimed solved. All epistemic boundaries (`M4` 3-kernel Lean 4 theorems vs. `M2` `VeriPB 3.0.2` certificates vs. `M1` LP screening vs. `OPEN`) are stated explicitly.

## Formalized Suites (52 Exported Theorems, 3 Independent Kernels)

All 52 theorems compile in Lean `v4.35.0-rc2` with zero `sorry`, zero `native_decide`, and strictly standard axioms (`propext`, `Quot.sound`, `Classical.choice`), verified across Lean 4's default kernel, `nanoda`, and `con-ron` via Palomar `lake comparator`:

| Palomar Configuration | Companion Manuscript | Theorems | Comparator Config |
| :--- | :--- | :---: | :--- |
| **Degree-Five Rigidity** | [Paper A](papers/paper-a/main.pdf) | **31** | [`formalizations/degree-five/comparator.json`](formalizations/degree-five/comparator.json) |
| **Weighted Composition & Granularity** | [Paper B](papers/paper-b/main.pdf) | **21** | [`formalizations/weighted-composition/comparator.json`](formalizations/weighted-composition/comparator.json) |

## Quick Verification

```bash
# Build shared core and both Palomar challenge/solution pairs
bash scripts/verify_lean.sh

# Run repository hygiene, size, module, and Palomar compliance audit
python3 scripts/verify_release_hygiene.py
```

## Documentation & Governance

- [REPRODUCIBILITY.md](REPRODUCIBILITY.md) — Step-by-step Lean 4, Palomar 3-kernel, and certificate replay instructions.
- [AI_DISCLOSURE.md](AI_DISCLOSURE.md) — Transparent Human vs. AI contribution and verification ledger.
- [CITATION.cff](CITATION.cff) — Citation metadata (pending final human author & DOI assignment).
- [LICENSE](LICENSE) — MIT License for Lean 4 / Python code; CC-BY-4.0 for manuscripts.
""",
        encoding="utf-8",
    )

    (DEST_ROOT / "LICENSE").write_text(
        """MIT License (Code, Lean 4 Formalizations, and Verification Scripts)

Copyright (c) 2026 [PENDING HUMAN AUTHOR SIGN-OFF — Release Gate G6]

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

Manuscripts (`papers/`): Licensed under Creative Commons Attribution 4.0
International (CC-BY-4.0), subject to final author release approval (Gate G6).
""",
        encoding="utf-8",
    )

    (DEST_ROOT / "CITATION.cff").write_text(
        """cff-version: 1.2.0
message: "If you use these Lean 4 formalizations or manuscripts, please cite as below (update author/DOI fields upon public release)."
title: "DegreeSensitivity: Lean 4 Formalizations for Degree-Five Boolean Rigidity and Weighted Fourier Granularity"
version: "0.1.0-rc1"
date-released: "2026-12-12"
license: MIT
authors:
  - family-names: "PENDING_HUMAN_AUTHOR_G6"
    given-names: "PENDING_HUMAN_AUTHOR_G6"
    orcid: "https://orcid.org/0000-0000-0000-0000"
repository-code: "PENDING_HUMAN_RELEASE_G8"
keywords:
  - boolean-functions
  - sensitivity
  - polynomial-degree
  - lean4
  - formal-verification
  - reed-muller-codes
""",
        encoding="utf-8",
    )

    (DEST_ROOT / "CHANGELOG.md").write_text(
        """# Changelog

## v0.1.0-rc1 (Local Release Candidate — 2026-12-12)

- Consolidated 52 three-kernel verified Lean 4 theorems (`leanprover/lean4:v4.35.0-rc2`) across a shared `DegreeSensitivity/` core library.
- Split trusted Palomar Comparator surfaces into two compact configurations:
  - `formalizations/degree-five/` (Paper A, 31 theorems)
  - `formalizations/weighted-composition/` (Paper B, 21 theorems)
- Included Paper A (complete human-readable proofs including $C_6$ perfect matching, $K_{3,3} \\setminus M \\cong C_6$, SNTC topological collapse, Weight-10 Convolution Capacity Obstruction, and $S_2 = 91$ full anomaly-budget bounds) and Paper B (including explicit M4-Core independent scope and full cleared dual appendices).
- Indexed all 820 `VeriPB 3.0.2` certificates (`746` Track A + `74` Track B) with explicit `M2` epistemic boundary and Zenodo archive plan.
""",
        encoding="utf-8",
    )

    (DEST_ROOT / "CONTRIBUTING.md").write_text(
        """# Contributing

1. Every exported theorem in `formalizations/*/Challenge.lean` must use only standard Mathlib primitives (`Fin`, `Finset`, `MvPolynomial`, etc.), zero `sorry` in `Solution.lean`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
2. All `.lean` files must begin with `module` and remain under 10,000 lines (with each `Challenge.lean` well under Palomar's 1,000-line / 100 KiB limit).
3. Run `bash scripts/verify_lean.sh` and `python3 scripts/verify_release_hygiene.py` before proposing changes.
4. Any AI-assisted contribution must be truthfully disclosed in accordance with `AI_DISCLOSURE.md` and fully reviewed by the submitting human contributor.
""",
        encoding="utf-8",
    )

    (DEST_ROOT / "REPRODUCIBILITY.md").write_text(
        """# Reproducibility Guide

## 1. Prerequisites

- Lean 4 toolchain specified in `lean-toolchain` (`leanprover/lean4:v4.35.0-rc2`)
- Palomar Comparator (`lake comparator`) with `nanoda` and `con-ron` kernels installed
- Python 3.10+ (standard library only for hygiene checks)

## 2. Independent 3-Kernel Lean 4 Verification

```bash
# Fetch mathlib cache and build shared library + both split configs
lake exe cache get
bash scripts/verify_lean.sh
```

`scripts/verify_lean.sh` builds `DegreeSensitivity`, `DegreeFiveChallenge`, `DegreeFiveSolution`, `WeightedCompositionChallenge`, and `WeightedCompositionSolution`, and runs `lake comparator` on BOTH:
- `formalizations/degree-five/comparator.json` (31 Paper A theorems)
- `formalizations/weighted-composition/comparator.json` (21 Paper B theorems)

## 3. Exact Rational/Integer Certificates & VeriPB Proofs

- Exact JSON duals and manifold data live under `artifacts/exact-duals/` with SHA-256 hashes in `artifacts/manifest.json`.
- The 820 `VeriPB 3.0.2` pseudo-Boolean refutations (`746` Track A + `74` Track B) are indexed in `artifacts/certificate-index/veripb_certificate_index.json` (large `.pbp` proof archives are designated for versioned Zenodo archival upon public release so the Git repository stays lightweight).
""",
        encoding="utf-8",
    )

    (DEST_ROOT / "AI_DISCLOSURE.md").write_text(
        """# AI-Assisted Research & Verification Disclosure

This repository and its companion manuscripts were prepared in accordance with transparent GenAI disclosure standards (NTU Research Integrity Guidelines, arXiv moderation policy, Zenodo GenAI policy, and Palomar Registry policy).

## Human Researcher Role
- Conceived the overarching formally verified research program, selected the Boolean degree--sensitivity frontier problem, authorized compute resources, established privacy and release-gate governance, directed research pivots across stages, and supplied iterative external mathematical reviews.
- Human authors bear sole scholarly responsibility for all public releases; no AI system is listed as an author.

## AI / Autonomous Agent Role
- Assisted with symbolic/computational exploration, LP/MILP/PB dual discovery, combinatorial and topological proof construction, Lean 4 formalization, automated verification orchestration, LaTeX manuscript drafting/revision, and release packaging.

## Machine Verification vs. Human Review Status
- **Completed Machine Verification**: All 52 exported theorems compile in Lean `v4.35.0-rc2` with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), independently checked by Lean 4 default kernel, `nanoda`, and `con-ron`. Separately, 820 pseudo-Boolean refutation proofs (`M2`) were checked by `VeriPB 3.0.2` (with the OPB-to-Lean semantic bridge explicitly marked pending).
- **Human Refereeing Status (Pre-Release Gate G5)**: Full line-by-line human mathematical verification of manuscript prose, references, and `Challenge.lean` statement faithfulness is required before any external public release (`G5`/`G6`/`G8`). No claim of external human peer review is made in this local release candidate.
""",
        encoding="utf-8",
    )

    verify_sh = """#!/usr/bin/env bash
set -euo pipefail

echo "=== [1/3] Building shared core and both Palomar challenge/solution configs ==="
lake build DegreeSensitivity DegreeFiveChallenge DegreeFiveSolution WeightedCompositionChallenge WeightedCompositionSolution

echo "=== [2/3] Palomar 3-kernel verification: formalizations/degree-five (31 theorems) ==="
lake comparator --config formalizations/degree-five/comparator.json

echo "=== [3/3] Palomar 3-kernel verification: formalizations/weighted-composition (21 theorems) ==="
lake comparator --config formalizations/weighted-composition/comparator.json

echo "ALL_DUAL_CONFIG_3KERNEL_PASSED"
"""
    (DEST_ROOT / "scripts" / "verify_lean.sh").write_text(verify_sh, encoding="utf-8", newline="\n")
    write_hygiene_script(DEST_ROOT)

    print(f"Built sanitized local release candidate at: {DEST_ROOT}")


if __name__ == "__main__":
    main()
