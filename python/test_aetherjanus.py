import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

from aetherjanus import Client, JanusError

ROOT = Path(__file__).resolve().parents[1]


class NativeClientTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.cli = Client(native=True) if os.environ.get("JANUS_NATIVE") == "1" else Client(os.environ["JANUS_BIN"], timeout=60)
        self.program = ROOT / "examples" / "assertion.json"

    def test_roundtrip_fork_recovery(self):
        archive = self.root / "example.janus"
        self.assertEqual(len(self.cli.validate(self.program)["digest"]), 64)
        report = self.cli.run(self.program, archive, fuel=10)
        self.assertEqual(report["state"]["status"], "AssertFailed")
        before = archive.read_bytes()
        self.assertTrue(before.startswith(b"janus:archive:v1\x00"))
        self.assertEqual(hashlib.sha256(before[:-32]).digest(), before[-32:])
        repeat = self.root / "repeat.janus"
        self.cli.run(self.program, repeat, fuel=10)
        self.assertEqual(before, repeat.read_bytes())
        self.assertTrue(self.cli.verify_archive(archive)["verified"])
        self.assertEqual(archive.read_bytes(), before)
        self.cli.fork(archive, name="alternative", step=2)
        self.cli.edit(archive, branch="alternative", assignments=["r1:i64:11"])
        with self.assertRaises(JanusError):
            self.cli.inspect(archive, branch="alternative", step=2)
        view = self.cli.inspect(archive, branch="alternative", step=2,
                                boundary="after_intervention")
        with self.assertRaises(TypeError):
            view.state["fuel"] = 99
        report = self.cli.resume(archive, branch="alternative", engine="vfr")
        self.assertEqual(report["state"]["status"], "Halted")
        self.assertEqual(report["state"]["step"], 5)
        self.assertEqual(self.cli.inspect(archive).state["status"], "AssertFailed")
        self.assertTrue(self.cli.explain(archive, branch="alternative",
                                         observe="reg:2")["conservative"])
        comparison = self.cli.compare(archive, left="main", right="alternative")
        self.assertIsNotNone(comparison["ancestor"])
        stable = archive.read_bytes()
        with self.assertRaises(JanusError):
            self.cli.edit(archive, branch="alternative", assignments=["r1:i64:99"])
        self.assertEqual(archive.read_bytes(), stable)
        lock = Path(str(archive) + ".lock")
        lock.write_text("simulated interrupted writer", encoding="utf-8")
        with self.assertRaises(JanusError) as ctx:
            self.cli.fork(archive, name="blocked", step=2)
        self.assertEqual(ctx.exception.code, 3)
        self.assertEqual(archive.read_bytes(), stable)
        lock.unlink()
        self.cli.fork(archive, name="recovered", step=2)
        self.assertTrue(self.cli.verify_archive(archive)["verified"])
        corrupted = self.root / "corrupt.janus"
        data = bytearray(stable)
        data[len(data) // 2] ^= 1
        corrupted.write_bytes(data)
        with self.assertRaises(JanusError) as ctx:
            self.cli.verify_archive(corrupted)
        self.assertEqual(ctx.exception.code, 4)

    def test_solve_verify(self):
        problem = ROOT / "examples" / "assertion-problem.json"
        certificate = self.root / "proof.jcert"
        report = self.cli.solve(problem, certificate=certificate)
        self.assertEqual(report["verdict"], "Optimal")
        self.assertEqual(report["witness"]["cost"], "1")
        self.assertEqual(report["witness"]["rank"], "2")
        self.assertEqual(self.cli.verify(problem, certificate)["claim"], "Optimal")
        parallel_proof = self.root / "parallel.jcert"
        parallel = self.cli.solve(problem, workers=4, certificate=parallel_proof)
        self.assertEqual(parallel["verdict"], report["verdict"])
        self.assertEqual(parallel["witness"], report["witness"])
        self.assertEqual(self.cli.verify(problem, parallel_proof)["claim"], "Optimal")
        archive = self.root / "proof.janus"
        self.cli.run(self.program, archive, fuel=10)
        attached = self.cli.attach_certificate(archive, certificate)
        stable = archive.read_bytes()
        self.assertIn(attached["certificate"], self.cli.verify_archive(archive)["certificates"])
        self.assertEqual(self.cli.attach_certificate(archive, certificate), attached)
        self.assertEqual(stable, archive.read_bytes())
        wrong = self.root / "wrong-genesis.janus"
        self.cli.run(self.program, wrong, fuel=9)
        with self.assertRaises(JanusError):
            self.cli.attach_certificate(wrong, certificate)
        partial = self.cli.solve(problem, max_candidates=0)
        self.assertEqual(partial["verdict"], "Unknown")
        bad = self.root / "bad.jcert"
        data = bytearray(certificate.read_bytes())
        data[-8] ^= 1
        bad.write_bytes(data)
        with self.assertRaises(JanusError):
            self.cli.verify(problem, bad)

    def test_benchmark(self):
        path = self.root / "bench.json"
        result = self.cli.bench(path, seed=42)
        self.assertEqual(result["forks"], 1000)
        self.assertEqual(json.loads(path.read_text())["rows"][-1]["reused"], 1998)


if __name__ == "__main__":
    unittest.main()
