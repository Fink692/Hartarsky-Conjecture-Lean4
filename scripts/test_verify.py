"""Tamper controls for the deposited transcript and the single-file build."""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import verify


class ReplayControls(unittest.TestCase):
    def setUp(self):
        root = verify.ROOT
        self.body = (root / "Hartarsky/Audit.lean").read_text(encoding="utf-8")
        self.log = (root / "verification/audit.txt").read_text(encoding="utf-8")
        self.summary = json.loads((root / "verification/summary.json").read_bytes())
        self.line = next(
            line
            for line in self.log.splitlines()
            if "'Hartarsky.upper_trace' depends" in line
        )

    def test_correspondence(self):
        self.assertEqual(
            verify.check_reports(self.body, self.log), self.summary["axioms"]
        )
        self.assertEqual(
            verify.check_reports(
                (verify.ROOT / verify.SINGLE).read_text(encoding="utf-8"), self.log
            ),
            self.summary["axioms"],
        )

    def test_rejects_bad_dependency_evidence(self):
        for mutated in (
            self.log.replace(self.line, ""),
            self.log + "\n" + self.line,
            self.log.replace(self.line, self.line.replace("propext", "unauthorized")),
            self.log.replace("theorem Hartarsky.conjecture14 :", "omitted :"),
        ):
            with self.subTest(log_length=len(mutated)), self.assertRaises(ValueError):
                verify.check_reports(self.body, mutated)

    def test_cant_drop_both_report_and_request(self):
        with self.assertRaisesRegex(ValueError, "Missing axiom report"):
            verify.check_reports(
                self.body.replace("#print axioms Hartarsky.upper_trace", ""),
                self.log.replace(self.line, ""),
            )

    def test_rejects_stale_standalone_and_unreachable_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            source = base / "checkout"
            for rel in self.summary["sha256"]:
                (source / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(verify.ROOT / rel, source / rel)
            with patch.object(verify, "ROOT", source):
                hashes, _ = verify.snapshot(base / "ok")
                self.assertEqual(hashes, self.summary["sha256"])
                single = source / verify.SINGLE
                single.write_bytes(single.read_bytes() + b" ")
                with self.assertRaisesRegex(
                    ValueError, "Standalone source out of date"
                ):
                    verify.snapshot(base / "stale")
                (source / "Hartarsky/Omitted.lean").write_bytes(b"-- detached\n")
                with self.assertRaisesRegex(ValueError, "Check omitted files"):
                    verify.snapshot(base / "detached")


if __name__ == "__main__":
    unittest.main(verbosity=2)
