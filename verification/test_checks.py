"""Failure tests for the audit parser and the bundled native certificate reader."""

from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import subprocess
import sys
import unittest

from check_release import ROOT, verify_named, verify_library


class AuditTests(unittest.TestCase):
    def test_target_list(self):
        raw = (ROOT / "audit/AXIOMS.txt").read_text(encoding="utf-8")
        self.assertEqual(len(verify_named(raw)), 70)
        lines = raw.splitlines()
        for bad in ("\n".join(lines[:-1]), "\n".join(lines[:-1] + lines[:1]),
                    raw.replace("propext", "sorryAx", 1), raw.replace("propext", "Lean.trustCompiler", 1),
                    raw.replace("GaussianBAI", "Unexpected", 1), raw + "warning\n"):
            with self.subTest(problem=bad[-35:]), self.assertRaises(ValueError):
                verify_named(bad)

    def test_missing_module(self):
        raw = (ROOT / "audit/MODULES.txt").read_text(encoding="utf-8")
        verify_library(raw)
        with self.assertRaises(ValueError):
            verify_library(raw.split("\n", 1)[1])


class NativeTests(unittest.TestCase):
    def test_rejections(self):
        exe = ROOT / "lean/.lake/build/bin/k4_replay"
        params = json.dumps(dict(alpha=[11, 25], k1=[11, 25], k2=[13, 25],
                                 cmax=[11, 25], D_LAM=10000, D_F=100000))
        lead = '{"params":' + params + ','
        # Use the real slice so detection must occur after a valid tree.
        with gzip.open(ROOT / "verification/small_k/k4_certificate.json.gz", "rt", encoding="utf-8") as f:
            fragment = f.read(4 * 1024 * 1024).split('"slices":{"0":', 1)[1]
        first, end = json.JSONDecoder().raw_decode(fragment)
        duplicated = lead + '"slices":{"0":' + fragment[:end] + ',"0":{}}}'
        first["blocks"].insert(1, first["blocks"][0])
        duplicate_block = lead + '"slices":{"0":' + json.dumps(first) + '}}'
        cases = [
            ('{}', "Empty root JSON object"),
            ('{"params":{"alpha":[11,25]}}', "Missing required field"),
            (duplicated, "Duplicate slice key '0'"),
            (duplicate_block, "duplicate block index"),
            ('{"params":' + params.replace('100000', '0') + '}', "Non-positive D_F"),
            ('{"slices":{}}', "params must precede"),
            (lead + '"params":{}}', "Duplicate params section"),
            (lead + '"slices":{"4":{}}}', "Unexpected slice key"),
            (lead + '"slices":{"-1":{}}}', "Unexpected slice key"),
            (lead + '"slices":{"0":{"blocks":[]}}}', "cuts must precede blocks"),
            (lead + '"interior":{"mode":"coupled_3regime","blocks":[]}}', "cuts must precede blocks"),
            ('{"params":' + params + '}{}', "Trailing non-whitespace data"),
        ]
        with TemporaryDirectory() as temp:
            p = Path(temp) / "bad.json"
            for data, reason in cases:
                with self.subTest(reason=reason):
                    p.write_text(data, encoding="utf-8")
                    result = subprocess.run([exe, p], capture_output=True, encoding="utf-8", timeout=20)
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(reason, result.stderr)


if __name__ == "__main__":
    if "--audit-only" in sys.argv:
        sys.argv.remove("--audit-only")
        unittest.main(defaultTest="AuditTests")
    else:
        unittest.main()
