"""Formal invariant proofs, counterexample regression tests, ablation failure-mode checks, and project linter tests."""
from __future__ import annotations

import json
import random
import time
from fractions import Fraction
from pathlib import Path

import pytest

from mri.autoresearch_loop import AutoresearchLedger
from mri.certificates import (
    beats_kushilevitz_exact,
    canonical_json_bytes,
    inverse_mobius_int,
    kushilevitz_rational_bracket_cert,
    mobius_transform_int,
    verify_boolean_witness,
    verify_exact_linear_dual_infeasibility,
    verify_kushilevitz_bracket_int,
    verify_weighted_outer_witness,
)
from mri.governance import (
    PINNED_RI_COMMIT,
    PINNED_RI_VERSION,
    EngineeringTier,
    MathValidityTier,
    NoveltyTier,
    VerificationProfile,
    import_ri,
    resolve_ri_root,
)
from mri.lean_gate import _strip_lean_comments, audit_lean_directory, audit_palomar_compliance
from mri.project_lint import (
    lint_bibtex_entries,
    lint_ei_instruction_governance,
    lint_ri_deployment,
    lint_text_encodings_and_eol,
    run_project_lint,
)
from mri.sync_ri import verify_ri_deployment

REPO_ROOT = Path(__file__).resolve().parents[1]


# ---------------------------------------------------------------------------
# M-I1: Exact arithmetic, algebraic involution, Farkas weak duality, & perf
# ---------------------------------------------------------------------------


def test_mi1_canonical_json_rejects_nan_inf_and_nonfinite_keys() -> None:
    for bad in (
        {"x": float("nan")},
        {"x": float("inf")},
        {"x": float("-inf")},
        {float("nan"): 1},
        {"nested": [1, float("inf")]},
    ):
        with pytest.raises((ValueError, TypeError)):
            canonical_json_bytes(bad)


def test_mi1_mobius_involution_exhaustive_n3_and_random_bigint() -> None:
    # Exhaustive proof over all 2^(2^3) = 256 Boolean functions on {0,1}^3
    for code in range(256):
        tt = [(code >> mask) & 1 for mask in range(8)]
        c = mobius_transform_int(tt, 3)
        assert inverse_mobius_int(c, 3) == tt

    # Randomized arbitrary-precision integer proof for n=0..7 (including >64-bit signed ints)
    rng = random.Random(20261212)
    for n in range(0, 8):
        vals = [rng.randint(-(1 << 100), (1 << 100)) for _ in range(1 << n)]
        c = mobius_transform_int(vals, n)
        assert inverse_mobius_int(c, n) == vals

    # Rejects bool, float, and negative n
    for fn in (mobius_transform_int, inverse_mobius_int):
        with pytest.raises(TypeError):
            fn([True, 0], 1)  # type: ignore[list-item]
        with pytest.raises(TypeError):
            fn([1.5, 0], 1)  # type: ignore[list-item]
        with pytest.raises(TypeError):
            fn([0, 1], True)  # type: ignore[arg-type]
        with pytest.raises(ValueError):
            fn([], -1)


def test_mi1_kushilevitz_bracket_soundness_and_exact_power_ties() -> None:
    # Exact power ties (6^k, 3^k) never beat Kushilevitz
    for k in range(1, 6):
        assert beats_kushilevitz_exact(6**k, 3**k) is False
        assert kushilevitz_rational_bracket_cert(6**k, 3**k) is None
    # (14, 5) strictly beats Kushilevitz with exact bracket (18, 11)
    br = kushilevitz_rational_bracket_cert(14, 5)
    assert br is not None
    p, q = br
    assert verify_kushilevitz_bracket_int(14, 5, p, q) is True
    assert beats_kushilevitz_exact(14, 5) is True
    assert beats_kushilevitz_exact(13, 5) is False
    assert verify_kushilevitz_bracket_int(14, 5, True, 11) is False  # type: ignore[arg-type]


def test_mi1_weighted_outer_rejects_bool_and_float_weights() -> None:
    # Ablation recurring failure mode #3
    tt = [0, 1, 1, 0]
    v_bool = verify_weighted_outer_witness(tt, [True, 1])  # type: ignore[list-item]
    assert v_bool.valid is False
    v_float = verify_weighted_outer_witness(tt, [1.5, 1])  # type: ignore[list-item]
    assert v_float.valid is False
    v_ok = verify_weighted_outer_witness(tt, [2, 1], claimed_max_wdeg=3)
    assert v_ok.valid is True
    assert v_ok.weighted_degree == 3


def test_mi1_farkas_weak_duality_and_counterexample_hardening() -> None:
    # Weak duality: NO dual can certify infeasibility of a feasible system
    rng = random.Random(42)
    for _ in range(50):
        x0 = [Fraction(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(3)]
        a_eq = [[Fraction(rng.randint(-2, 2)) for _ in range(3)]]
        b_eq = [sum(a * x for a, x in zip(a_eq[0], x0, strict=True))]
        a_ub = [[Fraction(rng.randint(-2, 2)) for _ in range(3)] for _ in range(2)]
        b_ub = [sum(a * x for a, x in zip(row, x0, strict=True)) + Fraction(rng.randint(0, 2)) for row in a_ub]
        lb = [x - Fraction(1) for x in x0]
        ub = [x + Fraction(1) for x in x0]
        y_eq = [Fraction(rng.randint(-3, 3))]
        y_ub = [Fraction(rng.randint(0, 3)), Fraction(rng.randint(0, 3))]
        ok, _, gap = verify_exact_linear_dual_infeasibility(a_eq, b_eq, a_ub, b_ub, y_eq, y_ub, lb, ub)
        assert ok is False and gap <= 0

    # Strict type checks (reject float and bool)
    assert verify_exact_linear_dual_infeasibility([[1.0]], [Fraction(2)], [], [], [Fraction(1)], [], [Fraction(0)], [Fraction(1)])[0] is False  # type: ignore[list-item]
    assert verify_exact_linear_dual_infeasibility([[Fraction(1)]], [Fraction(2)], [], [], [True], [], [Fraction(0)], [Fraction(1)])[0] is False  # type: ignore[list-item]
    # Ragged rows, mismatched bounds, inverted bounds
    assert verify_exact_linear_dual_infeasibility([[Fraction(1), Fraction(0)], [Fraction(1)]], [Fraction(0), Fraction(0)], [], [], [Fraction(1), Fraction(1)], [], [Fraction(0), Fraction(0)], [Fraction(1), Fraction(1)])[0] is False
    assert verify_exact_linear_dual_infeasibility([[Fraction(1)]], [Fraction(2)], [], [], [Fraction(1)], [], [Fraction(0), Fraction(0)], [Fraction(1)])[0] is False
    assert verify_exact_linear_dual_infeasibility([[Fraction(1)]], [Fraction(2)], [], [], [Fraction(1)], [], [Fraction(2)], [Fraction(1)])[0] is False
    # Ablation recurring failure mode #4: empty a_eq & a_ub with inverted or mismatched var_lb/var_ub
    assert verify_exact_linear_dual_infeasibility([], [], [], [], [], [], [Fraction(2)], [Fraction(1)])[0] is False
    assert verify_exact_linear_dual_infeasibility([], [], [], [], [], [], [Fraction(0), Fraction(0)], [Fraction(1)])[0] is False
    # One-sided None bounds work cleanly
    ok_none, _, gap_none = verify_exact_linear_dual_infeasibility(
        [[Fraction(1)]], [Fraction(-1)], [], [], [Fraction(1)], [], [Fraction(0)], [None]
    )
    assert ok_none is True and gap_none == Fraction(1)


def test_mi1_perf_n14_under_30ms() -> None:
    n = 14
    tt = [0 if x == 0 else (1 if x.bit_count() <= 2 else (x.bit_count() & 1)) for x in range(1 << n)]
    t0 = time.perf_counter()
    verdict = verify_boolean_witness(tt, n)
    ms = (time.perf_counter() - t0) * 1000.0
    assert verdict.valid is True
    assert verdict.degree == 14
    assert verdict.max_sensitivity == 14
    assert ms < 30.0, f"n=14 verify_boolean_witness took {ms:.1f} ms (budget < 30 ms)"


# ---------------------------------------------------------------------------
# M-I2: Lean 4 nested comments, string/char literals, & Palomar compliance
# ---------------------------------------------------------------------------


def test_mi2_lean_gate_nested_comments_strings_char_literals_and_palomar(tmp_path: Path) -> None:
    # Nested block comments
    assert "sorry" not in _strip_lean_comments("/- outer /- inner -/ sorry -/ def x := 1")
    assert "sorry" in _strip_lean_comments("/- outer /- inner -/ -/ sorry")
    # String literals masked (ablation recurring failure mode #1)
    assert "sorry" not in _strip_lean_comments('def msg := "sorry not a tactic" -- ok')
    assert "sorry" not in _strip_lean_comments(r'def msg := "escaped \"sorry\" here"')
    # Char literal '\"' must NOT start a string literal (ablation recurring failure mode #2)
    assert "sorry" in _strip_lean_comments("def q := '\\\"'\ntheorem bad : True := by sorry\n")

    # Challenge.lean allows sorry ONLY; still blocks admit / debug.skipKernelTC / sorryAsAxiom / native_decide
    d1 = tmp_path / "pal_ok"
    d1.mkdir()
    (d1 / "DemoChallenge.lean").write_text("module -- header comment\ntheorem t : True := by sorry\n", encoding="utf-8")
    (d1 / "Demo.lean").write_text('module\ndef s := "sorry"\ndef c := \'\\"\'\ntheorem t : True := trivial\n', encoding="utf-8")
    (d1 / "comparator.json").write_text(
        json.dumps({"enable_nanoda": True, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}),
        encoding="utf-8",
    )
    res_ok = audit_palomar_compliance(d1)
    assert res_ok.static_clean is True, res_ok.findings

    # Non-standard axiom, missing module, or debug.skipKernelTC caught by audit_palomar_compliance
    d2 = tmp_path / "pal_bad"
    d2.mkdir()
    (d2 / "BadChallenge.lean").write_text("set_option debug.skipKernelTC true\ntheorem t : True := by sorry\n", encoding="utf-8")
    (d2 / "comparator.json").write_text(
        json.dumps({"enable_nanoda": False, "axioms": ["propext", "Lean.ofReduceBool"]}),
        encoding="utf-8",
    )
    res_bad = audit_palomar_compliance(d2)
    assert res_bad.static_clean is False
    joined = "\n".join(res_bad.findings)
    assert "debug.skipKernelTC" in joined
    assert "module" in joined
    assert "enable_nanoda" in joined
    assert "Lean.ofReduceBool" in joined

    # Legacy label "axiom_decl" preserved (ablation recurring failure mode #5)
    d3 = tmp_path / "ax"
    d3.mkdir()
    (d3 / "Ax.lean").write_text("axiom fake : False\n", encoding="utf-8")
    res_ax = audit_lean_directory(d3)
    assert any("axiom_decl" in f for f in res_ax.findings)


# ---------------------------------------------------------------------------
# M-I3: Autoresearch ledger strictness & integrity parity
# ---------------------------------------------------------------------------


def test_mi3_autoresearch_ledger_finite_and_integrity(tmp_path: Path) -> None:
    ledger = AutoresearchLedger(tmp_path)
    ledger.append(
        commit="abc1234",
        metric_value=1.5,
        memory_gb=0.25,
        status="keep",
        description="clean\rrun\nwith\ttabs",
        wall_seconds=1.2,
        verifier_sha256="0" * 64,
        trust_tier="M2_EXACT_CERTIFIED",
    )
    ok, errs = ledger.verify_integrity()
    assert ok is True, errs

    with pytest.raises(ValueError):
        ledger.append(
            commit="abc1234",
            metric_value=float("nan"),
            memory_gb=0.1,
            status="keep",
            description="nan metric",
            wall_seconds=1.0,
            verifier_sha256="0" * 64,
            trust_tier="M2_EXACT_CERTIFIED",
        )
    with pytest.raises(ValueError):
        ledger.append(
            commit="abc1234",
            metric_value=1.0,
            memory_gb=0.1,
            status="keep",
            description="bad tier",
            wall_seconds=1.0,
            verifier_sha256="0" * 64,
            trust_tier="FAKE_TIER",
        )
    # Tampering TSV breaks integrity
    ledger.tsv_path.write_text(ledger.tsv_path.read_text(encoding="utf-8") + "extra\t0\t0\tkeep\tghost\n", encoding="utf-8")
    ok2, errs2 = ledger.verify_integrity()
    assert ok2 is False and any("mismatch" in e for e in errs2)


# ---------------------------------------------------------------------------
# M-I4: 3-axis anti-conflation governance
# ---------------------------------------------------------------------------


def test_mi4_verification_profile_anti_conflation() -> None:
    prof = VerificationProfile(
        engineering=EngineeringTier.E3_RI_SCORE_REPLAY_VERIFIED,
        math_validity=MathValidityTier.M2_EXACT_CERTIFIED,
        novelty=NoveltyTier.N3_CANDIDATE_ORIGINAL,
        semantic_bridge_complete=False,
    )
    assert prof.to_dict()["semantic_bridge_complete"] is False

    # Incomplete semantic bridge MUST fail closed on M3/M4
    with pytest.raises(ValueError):
        VerificationProfile(
            engineering=EngineeringTier.E3_RI_SCORE_REPLAY_VERIFIED,
            math_validity=MathValidityTier.M4_KERNEL_VERIFIED,
            novelty=NoveltyTier.N3_CANDIDATE_ORIGINAL,
            semantic_bridge_complete=False,
        )
    with pytest.raises(TypeError):
        VerificationProfile(
            engineering=EngineeringTier.E3_RI_SCORE_REPLAY_VERIFIED,
            math_validity=MathValidityTier.M4_KERNEL_VERIFIED,
            novelty=NoveltyTier.N3_CANDIDATE_ORIGINAL,
            semantic_bridge_complete=1,  # type: ignore[arg-type]
        )


# ---------------------------------------------------------------------------
# M-I5: Executable bug-to-check project linter (negative & positive controls)
# ---------------------------------------------------------------------------


def test_mi5_project_lint_negative_controls_and_repo_pass(tmp_path: Path) -> None:
    # Negative controls: UTF-8 BOM, UTF-16LE BOM, .sh CRLF, @inproceedings journal=, stray CLAUDE.md, stale RI pin
    (tmp_path / "utf8bom.json").write_bytes(b"\xef\xbb\xbf{}")
    (tmp_path / "utf16.json").write_bytes(b"\xff\xfe" + "{}".encode("utf-16-le"))
    (tmp_path / "run.sh").write_bytes(b"#!/bin/sh\r\necho hi\r\n")
    enc_findings = lint_text_encodings_and_eol(tmp_path)
    assert any("UTF-8 BOM" in f for f in enc_findings)
    assert any("UTF-16" in f for f in enc_findings)
    assert any("CRLF" in f for f in enc_findings)

    # Stale .ri/runtime pin negative control
    stale_rt = tmp_path / ".ri" / "runtime" / "ri"
    stale_rt.mkdir(parents=True)
    (tmp_path / ".ri" / "PINNED_COMMIT.txt").write_bytes((PINNED_RI_COMMIT + "\n").encode("utf-8"))
    (tmp_path / ".ri" / "runtime" / "PINNED_COMMIT.txt").write_bytes(("0" * 40 + "\n").encode("utf-8"))
    (stale_rt / "__init__.py").write_text('__version__ = "0.5.4.dev0"\n', encoding="utf-8")
    ri_findings = lint_ri_deployment(tmp_path)
    assert any("00000000" in f for f in ri_findings)
    assert any("0.5.4.dev0" in f for f in ri_findings)

    bib = tmp_path / "bad.bib"
    bib.write_text("@inproceedings{foo2025,\n  title={T},\n  journal={BadVenue}\n}\n", encoding="utf-8")
    assert any("journal=" in f for f in lint_bibtex_entries(bib))

    (tmp_path / ".ewk.json").write_text(
        json.dumps({"strict_instruction_inventory": True, "max_instruction_bytes": 128, "instruction_files": ["AGENTS.md"]}),
        encoding="utf-8",
    )
    (tmp_path / "AGENTS.md").write_text("Minimal root rule.\n", encoding="utf-8")
    (tmp_path / "CLAUDE.md").write_text("Unlisted stray instructions.\n", encoding="utf-8")
    assert any("CLAUDE.md" in f for f in lint_ei_instruction_governance(tmp_path))

    # Positive control on the real repository
    report = run_project_lint(REPO_ROOT)
    assert report.ok is True, report.findings
    assert report.checks_run == 5
    assert verify_ri_deployment(REPO_ROOT)["ok"] is True


# ---------------------------------------------------------------------------
# M-I6: Pinned RI v0.5.5 deployment parity & end-to-end I7/I8/I9 checks
# ---------------------------------------------------------------------------


def test_mi6_ri_v055_deployment_attestation_utf8_and_zero_obs_replay(tmp_path: Path) -> None:
    root = resolve_ri_root()
    assert root is not None
    expected_runtime = (REPO_ROOT / ".ri" / "runtime").resolve()
    assert root.resolve() == expected_runtime
    assert (REPO_ROOT / ".ri" / "PINNED_COMMIT.txt").read_text(encoding="utf-8").strip() == PINNED_RI_COMMIT
    assert (expected_runtime / "PINNED_COMMIT.txt").read_text(encoding="utf-8").strip() == PINNED_RI_COMMIT

    ri_mod = import_ri()
    assert ri_mod.__version__ == PINNED_RI_VERSION
    assert Path(ri_mod.__file__).resolve().is_relative_to(expected_runtime)

    from ri import agent_api  # type: ignore[import-not-found]
    from ri.__main__ import dispatch as ri_dispatch, parser as ri_parser  # type: ignore[import-not-found]
    from ri.campaign import Campaigns, Sensitivity  # type: ignore[import-not-found]
    from ri.contracts import RIError, canonical, digest, from_json  # type: ignore[import-not-found]
    from ri.discovery import Discovery  # type: ignore[import-not-found]
    from ri.ledger import Ledger  # type: ignore[import-not-found]
    from ri.report import export_research_package, replay_research_package  # type: ignore[import-not-found]

    # I8-ext: global from_json(bytes/bytearray) rejects UTF-8 BOM & UTF-16LE BOM
    for bad in (b"\xef\xbb\xbf" + b'{"ok":1}', b"\xff\xfe" + '{"ok":1}'.encode("utf-16-le")):
        with pytest.raises(RIError):
            from_json(bad)
        with pytest.raises(RIError):
            from_json(bytearray(bad))

    # I7-ext via MRI VerificationProfile.to_ri_attestation()
    prof = VerificationProfile(
        engineering=EngineeringTier.E3_RI_SCORE_REPLAY_VERIFIED,
        math_validity=MathValidityTier.M4_KERNEL_VERIFIED,
        novelty=NoveltyTier.N3_CANDIDATE_ORIGINAL,
        semantic_bridge_complete=True,
    )
    att = prof.to_ri_attestation(
        subject="DegreeSensitivity Theorem",
        artifact_sha256="a" * 64,
        verifier_kind="FORMAL_KERNEL",
        independent_verifiers=("lean4", "nanoda", "con-ron"),
        assumptions_whitelist=("Classical.choice", "Quot.sound", "propext"),
    )
    assert att.validity.value == "M4_KERNEL_VERIFIED"
    with pytest.raises(RIError):
        prof.to_ri_attestation(
            subject="Injected\n## Fake",
            artifact_sha256="a" * 64,
            verifier_kind="FORMAL_KERNEL",
            independent_verifiers=("lean4",),
            assumptions_whitelist=("propext",),
        )
    with pytest.raises(RIError):
        prof.to_ri_attestation(
            subject="Dup Assumptions",
            artifact_sha256="a" * 64,
            verifier_kind="FORMAL_KERNEL",
            independent_verifiers=("lean4",),
            assumptions_whitelist=("propext", "propext"),
        )

    # I9 + CLI `ri discovery attest` + agent_api overview on pure-theory (replayed_obs == 0) ledger
    db = tmp_path / "math.sqlite3"
    ledger = Ledger(db)
    ledger.init("theory")
    q = ledger.question("MRI RI v0.5.5 deployment check")
    Campaigns(ledger).set_question_visibility(q, b"k" * 32, Sensitivity.PUBLIC, reason="test")
    cli_out = ri_dispatch(ri_parser().parse_args([
        "--db", str(db), "discovery", "attest", q,
        "--subject", "CLI M4 Theorem",
        "--artifact-sha256", "b" * 64,
        "--verifier-kind", "FORMAL_KERNEL",
        "--verifiers", "lean4", "nanoda",
        "--assumptions", "Classical.choice", "propext",
        "--semantic-bridge-complete",
        "--engineering", "E3_SCORE_REPLAY_VERIFIED",
        "--validity", "M4_KERNEL_VERIFIED",
        "--novelty", "N3_CANDIDATE_ORIGINAL",
    ]))
    assert isinstance(cli_out, dict) and len(cli_out["id"]) == 64
    Discovery(ledger).record_attestation(q, att)
    ov = agent_api.research_overview(ledger, q)
    assert len(ov["attestations"]) == 2

    pkg = tmp_path / "pkg"
    export_research_package(ledger, q, pkg)
    rep = replay_research_package(pkg)
    assert rep["replay_available"] is False
    assert rep["capability"] == "CHECKSUM_VERIFIED_PACKAGE_NO_OBSERVATIONS"
    assert rep["attestations_verified"] == 2

    # Tampering bundle attestations on unpinned zero-obs replay MUST fail (I9)
    mf = json.loads((pkg / "manifest.json").read_text(encoding="utf-8"))
    mf["bundle"]["attestations"] = []
    mf["bundle_sha256"] = digest(canonical(mf["bundle"]).encode())
    (pkg / "manifest.json").write_text(json.dumps(mf, indent=2, sort_keys=True), encoding="utf-8")
    with pytest.raises(RIError):
        replay_research_package(pkg)
