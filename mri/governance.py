"""Project-level EI + RI v0.5.5 governance bridge for Mathematical Research Infrastructure (MRI)."""
from __future__ import annotations

import os
import sys
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Any

from mri.certificates import canonical_json_bytes, sha256_obj


class EngineeringTier(str, Enum):
    """Axis E: Engineering reproducibility (never implies mathematical validity)."""

    E0_UNVERIFIED = "E0_UNVERIFIED"
    E1_LOGGED = "E1_LOGGED"
    E2_ENV_REPRODUCIBLE = "E2_ENV_REPRODUCIBLE"
    E3_RI_SCORE_REPLAY_VERIFIED = "E3_RI_SCORE_REPLAY_VERIFIED"


class MathValidityTier(str, Enum):
    """Axis M: Mathematical validity of a claim or certificate."""

    M0_HEURISTIC = "M0_HEURISTIC"
    M1_SOLVER_REPORTED = "M1_SOLVER_REPORTED"
    M2_EXACT_CERTIFIED = "M2_EXACT_CERTIFIED"
    M3_COMPLETE_PROOF = "M3_COMPLETE_PROOF"
    M4_KERNEL_VERIFIED = "M4_KERNEL_VERIFIED"


class NoveltyTier(str, Enum):
    """Axis N: Novelty and significance relative to public mathematical literature."""

    N0_UNREVIEWED = "N0_UNREVIEWED"
    N1_KNOWN_REPRODUCTION = "N1_KNOWN_REPRODUCTION"
    N2_ALTERNATIVE_PROOF = "N2_ALTERNATIVE_PROOF"
    N3_CANDIDATE_ORIGINAL = "N3_CANDIDATE_ORIGINAL"
    N4_NOVELTY_CLEARED = "N4_NOVELTY_CLEARED"


@dataclass(frozen=True)
class VerificationProfile:
    """Orthogonal (E, M, N) verification profile preventing trust-axis conflation (M-I4 / RI I7)."""

    engineering: EngineeringTier
    math_validity: MathValidityTier
    novelty: NoveltyTier
    note: str = ""
    semantic_bridge_complete: bool = True

    def __post_init__(self) -> None:
        if type(self.semantic_bridge_complete) is not bool:
            raise TypeError(
                f"semantic_bridge_complete must be a strict bool, got {type(self.semantic_bridge_complete).__name__}"
            )
        if not self.semantic_bridge_complete and self.math_validity in (
            MathValidityTier.M3_COMPLETE_PROOF,
            MathValidityTier.M4_KERNEL_VERIFIED,
        ):
            raise ValueError(
                "Incomplete semantic bridge caps mathematical validity at <= M2_EXACT_CERTIFIED "
                f"(refused {self.math_validity.value})"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "engineering": self.engineering.value,
            "math_validity": self.math_validity.value,
            "novelty": self.novelty.value,
            "note": self.note,
            "semantic_bridge_complete": self.semantic_bridge_complete,
        }

    def to_ri_attestation(
        self,
        *,
        subject: str,
        artifact_sha256: str,
        verifier_kind: str,
        independent_verifiers: tuple[str, ...],
        assumptions_whitelist: tuple[str, ...] = (),
    ) -> Any:
        """Convert this profile into a pinned RI v0.5.5 VerificationAttestation."""
        import_ri()
        from ri.contracts import (  # type: ignore[import-not-found]
            EngineeringTier as RIEngineeringTier,
            NoveltyTier as RINoveltyTier,
            ValidityTier as RIValidityTier,
            VerificationAttestation,
        )

        eng_map = {
            EngineeringTier.E0_UNVERIFIED: RIEngineeringTier.E0_UNVERIFIED,
            EngineeringTier.E1_LOGGED: RIEngineeringTier.E1_LOGGED,
            EngineeringTier.E2_ENV_REPRODUCIBLE: RIEngineeringTier.E2_ENV_REPRODUCIBLE,
            EngineeringTier.E3_RI_SCORE_REPLAY_VERIFIED: RIEngineeringTier.E3_SCORE_REPLAY_VERIFIED,
        }
        return VerificationAttestation(
            subject=subject,
            artifact_sha256=artifact_sha256,
            verifier_kind=verifier_kind,
            independent_verifiers=independent_verifiers,
            assumptions_whitelist=assumptions_whitelist,
            semantic_bridge_complete=self.semantic_bridge_complete,
            engineering=eng_map[self.engineering],
            validity=RIValidityTier(self.math_validity.value),
            novelty=RINoveltyTier(self.novelty.value),
            note=self.note,
        )


class MathTrustTier(str, Enum):
    """Deprecated single-axis trust ladder retained for backward compatibility with Tier-0 logs."""

    L0_NUMERIC_HEURISTIC = "L0_NUMERIC_HEURISTIC"
    L1_EXACT_ARITHMETIC_CERTIFIED = "L1_EXACT_ARITHMETIC_CERTIFIED"
    L2_RI_SCORE_REPLAY_VERIFIED = "L2_RI_SCORE_REPLAY_VERIFIED"
    L3_LEAN4_KERNEL_VERIFIED = "L3_LEAN4_KERNEL_VERIFIED"


PINNED_RI_VERSION = "0.5.5.dev0"
PINNED_RI_COMMIT = "c307de982a3bb9ebd43e609c8e7dc68f9e0122d3"

DEFAULT_RI_CANDIDATES = (
    Path(__file__).resolve().parents[1] / ".ri" / "runtime",
    Path(r"D:\codex\cache\ri-0.5.5"),
    Path(r"d:\桌面\Research Infrastructure"),
)


def resolve_ri_root() -> Path | None:
    """Locate a readable Research-Infrastructure root containing the `ri` package."""
    env_root = os.environ.get("RI_ROOT")
    candidates: list[Path] = []
    if env_root:
        candidates.append(Path(env_root))
    candidates.extend(DEFAULT_RI_CANDIDATES)
    for cand in candidates:
        init_file = cand / "ri" / "__init__.py"
        try:
            if init_file.is_file():
                init_file.read_bytes()
                return cand
        except OSError:
            continue
    return None


def import_ri() -> Any:
    """Import pinned Research Infrastructure (`ri`) or raise a clear diagnostic error."""
    root = resolve_ri_root()
    if root is None:
        raise RuntimeError(
            "Unable to read Research-Infrastructure (`ri` package). "
            "Set RI_ROOT to a readable copy of Koooki3/Research-Infrastructure "
            f"(pinned {PINNED_RI_VERSION} @ {PINNED_RI_COMMIT[:8]})."
        )
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    import ri  # type: ignore[import-not-found]

    return ri


def write_frozen_protocol(path: Path, payload: dict[str, Any]) -> str:
    """Write a canonical frozen protocol JSON and return its SHA-256 digest."""
    path.parent.mkdir(parents=True, exist_ok=True)
    digest = sha256_obj(payload)
    wrapped = {
        "protocol_sha256": digest,
        "protocol": payload,
    }
    path.write_bytes(canonical_json_bytes(wrapped) + b"\n")
    return digest
