"""Verify an already-reviewed worker patch against the main working tree."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from assignment_support import workers as assigned_workers


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def save(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def book(canon):
    return next(number for number, highest in enumerate((203, 746, 833, 1253, 1310, 1399, 1752), 1)
                if canon <= highest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=int, choices=[row["worker"] for row in assigned_workers(HERE)])
    parser.add_argument("batch", type=int)
    parser.add_argument("--extra-test", action="append", default=[])
    parser.add_argument("--extra-fixture", action="append", default=[])
    args = parser.parse_args()
    directory = HERE / "integration" / f"worker-{args.worker}-batch-{args.batch:03}"
    review = json.loads((directory / "review.json").read_text(encoding="utf-8"))
    if review["status"] == "integrated_and_verified":
        raise SystemExit("Batch already integrated and verified")
    books = sorted({book(int(identity.split(":")[1])) for identity in review["batch_receipt_ids"]})
    paths = review["code_and_regression_paths"]
    python = [sys.executable, "-X", "utf8"]
    steps = [("lake-build", ["lake", "build"]),
             ("proof-audit", python + ["tools/audit.py"])]
    fixtures = {path for path in paths if path.endswith(".lean") and
                (path.startswith("tests/") or path.startswith("review/audit/"))}
    fixtures.update(args.extra_fixture)
    for index, fixture in enumerate(sorted(fixtures), 1):
        steps.append((f"regression-{index:02}", ["lake", "env", "lean", "-j", "1", fixture]))
    tests = {"tests/test_stage4_reconciliation.py", "tests/test_stage4_declaration_provenance.py"}
    for number in books:
        if number == 1:
            generator = "tools/stage4_coverage.py"
        else:
            generator = f"tools/stage4_book{number}_coverage.py"
            tests.add(f"tests/test_stage4_book{number}_inventory.py")
        if number == 6:
            steps.append(("historical-witnesses", python + ["tools/book6_1983_witnesses.py"]))
        steps.append((f"book-{number}-coverage", python + [generator]))
    steps.extend([
        ("reconciliation", python + ["tools/reconcile_stage4_witnesses.py"]),
        ("seven-book-assessment", python + ["tools/stage4_seven_book_assessment.py"]),
    ])
    tests.update(path for path in paths if path.startswith("tests/test_") and path.endswith(".py"))
    tests.update(args.extra_test)
    steps.append(("python-tests", python + ["-m", "pytest", "-q", *sorted(tests)]))
    checkpoint = directory / "main-verification.json"
    result = {"worker_commit": review["worker_commit"], "books": books, "steps": [], "passed": False}
    for name, command in steps:
        print(f"Running {name}", flush=True)
        log = directory / f"{name}.log"
        with log.open("wb") as stream:
            process = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
        result["steps"].append({"name": name, "command": command, "exit_code": process.returncode,
                                "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
                                "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()})
        save(checkpoint, result)
        if process.returncode:
            raise SystemExit(f"{name} failed. See {log}")
    result["passed"] = True
    save(checkpoint, result)
    print("All batch verification steps passed. Coordinator review and selective integration commit remain required.")


if __name__ == "__main__":
    main()
