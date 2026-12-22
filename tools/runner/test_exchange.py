"""The shared exchange: jobs pushed by anyone, claimed once, results' text
pushed back. Two clones of one bare repository stand for two machines,
mac-a and mac-b."""
import json
import os
import select
import signal
import subprocess
import tempfile
import threading
import time
import unittest
from pathlib import Path

from exchange import Exchange, publishable


def git(cwd, *args):
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, check=True).stdout


def seed(root):
    """A bare remote with jobs/ and results/, and a clone a 'submitter' uses."""
    remote = root / "remote.git"
    git(root, "init", "--quiet", "--bare", "-b", "main", str(remote))
    submitter = root / "submitter"
    git(root, "clone", "--quiet", str(remote), str(submitter))
    configure(submitter)
    (submitter / "jobs").mkdir()
    (submitter / "results").mkdir()
    (submitter / "jobs/.keep").write_text("")
    (submitter / "results/.keep").write_text("")
    git(submitter, "add", "-A")
    git(submitter, "commit", "--quiet", "-m", "the exchange")
    git(submitter, "push", "--quiet", "-u", "origin", "main")
    return remote, submitter


def configure(clone):
    git(clone, "config", "user.name", "test")
    git(clone, "config", "user.email", "test@example.invalid")
    git(clone, "config", "commit.gpgsign", "false")


def machine(root, remote, name):
    clone = root / name
    git(root, "clone", "--quiet", str(remote), str(clone))
    configure(clone)
    return Exchange(clone, name)


class SharedExchange(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.remote, self.submitter = seed(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def submit(self, name):
        (self.submitter / "jobs" / name).write_text(json.dumps({"type": "test", "fork_commit": "0" * 40}))
        git(self.submitter, "add", "jobs")
        git(self.submitter, "commit", "--quiet", "-m", f"queue {name}")
        git(self.submitter, "push", "--quiet")

    def test_a_pushed_job_is_pending_until_a_runner_claims_it_and_results_come_back_as_text(self):
        a = machine(self.root, self.remote, "mac-a")
        self.submit("3001-a.json")
        self.assertEqual(a.pending(), [])
        a.refresh()
        self.assertEqual([p.name for p in a.pending()], ["3001-a.json"])
        out = a.claim(a.pending()[0])
        self.assertIsNotNone(out)
        self.assertEqual(a.pending(), [])
        # The job's results: text a reader needs, and a build tree nobody does.
        (out / "verdict.json").write_text('{"status": "passed"}\n')
        (out / "samples").mkdir()
        (out / "samples/run-1.tsv").write_text("a\tb\n")
        (out / "target-old").mkdir()
        (out / "target-old/big.json").write_text("{}")
        (out / "bench").mkdir()
        (out / "bench/Cargo.toml").write_text("[package]")
        (out / "bench/README.md").write_text("fetched")
        (out / "binary").write_bytes(b"\x00" * 10)
        a.publish(out, "3001-a: passed")
        git(self.submitter, "pull", "--quiet")
        published = sorted(p.relative_to(self.submitter / "results" / out.name).as_posix() for p in (self.submitter / "results" / out.name).rglob("*") if p.is_file())
        self.assertEqual(published, ["claimed.json", "samples/run-1.tsv", "verdict.json"])

    def test_two_machines_claiming_one_job_leave_exactly_one_claim(self):
        a = machine(self.root, self.remote, "mac-a")
        b = machine(self.root, self.remote, "mac-b")
        self.submit("3002-b.json")
        a.refresh()
        b.refresh()
        job_on_a, job_on_b = a.pending()[0], b.pending()[0]
        first = a.claim(job_on_a)
        second = b.claim(job_on_b)
        self.assertIsNotNone(first)
        self.assertIsNone(second, "the later push is rejected, the claim withdrawn")
        git(self.submitter, "pull", "--quiet")
        claims = [d.name for d in (self.submitter / "results").glob("3002-b.*")]
        self.assertEqual(len(claims), 1)
        self.assertTrue(claims[0].endswith("-mac-a"))
        b.refresh()
        self.assertEqual(b.pending(), [], "b sees a's claim")

    def test_a_folder_without_git_is_a_private_exchange(self):
        private = self.root / "private"
        (private / "jobs").mkdir(parents=True)
        (private / "results").mkdir()
        ex = Exchange(private, "local")
        (private / "jobs/3003-c.json").write_text("{}")
        out = ex.claim(ex.pending()[0])
        self.assertTrue((out / "claimed.json").exists())
        ex.publish(out, "nothing to push")
        self.assertEqual(ex.pending(), [])


class PrivateExchange(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "jobs").mkdir()
        (self.root / "results").mkdir()
        self.exchange = Exchange(self.root, "local")

    def tearDown(self):
        self.tmp.cleanup()

    def queue(self, name):
        (self.root / "jobs" / name).write_text("{}")

    def names(self):
        return [p.name for p in self.exchange.pending()]

    def test_results_belong_to_the_job_they_name_and_to_no_other(self):
        for name in ("a.json", "a.b.json", "c.json"):
            self.queue(name)
        (self.root / "results/a.b.20261222T000000Z-local").mkdir()
        (self.root / "results/c").mkdir()  # names no job
        self.assertEqual(self.names(), ["a.json", "c.json"])

    @unittest.skipUnless(hasattr(select, "kqueue"), "this system has no kqueue")
    def test_an_idle_runner_sleeps_until_a_job_comes_or_it_is_told_to_stop(self):
        # The wait ends by itself after a minute, so far less shows what ended it.
        def waited():
            start = time.monotonic()
            self.exchange.wait()
            return time.monotonic() - start

        self.queue("before.json")  # between the last look and the wait
        self.assertLess(waited(), 30)
        self.assertEqual(self.names(), ["before.json"])
        threading.Timer(0.3, self.queue, ["during.json"]).start()
        self.assertGreater(waited(), 0.2, "nothing had changed since the last wait")
        self.assertEqual(self.names(), ["before.json", "during.json"])
        told = []
        old = signal.signal(signal.SIGTERM, lambda *_: told.append(True))
        try:
            threading.Timer(0.3, os.kill, [os.getpid(), signal.SIGTERM]).start()
            self.assertLess(waited(), 30)
        finally:
            signal.signal(signal.SIGTERM, old)
        self.assertEqual(told, [True])


class Publishable(unittest.TestCase):
    def test_kinds_sizes_and_build_trees(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "runner.log").write_text("x")
            (out / "huge.txt").write_bytes(b"x" * (20 * 1024 * 1024 + 1))
            (out / "lib-old").mkdir()
            (out / "lib-old/.git").mkdir()
            (out / "lib-old/README.md").write_text("fetched library")
            (out / "mutants-last").mkdir()
            (out / "mutants-last/outcomes.json").write_text("{}")
            self.assertEqual([p.relative_to(out).as_posix() for p in publishable(out)], ["mutants-last/outcomes.json", "runner.log"])


if __name__ == "__main__":
    unittest.main()
