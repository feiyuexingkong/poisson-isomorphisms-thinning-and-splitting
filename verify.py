"""Check release file digests and, optionally, a Lean axiom report."""
import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROJECTS = ("universal", "finite", "groups", "thinning", "reflection")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check_files():
    seen = set()
    errors = []
    for line in (ROOT / "SHA256SUMS").read_text("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        fn = (ROOT / name).resolve()
        if not re.fullmatch(r"[a-f0-9]{64}", digest) or ROOT not in fn.parents or name in seen:
            raise SystemExit(f"Invalid manifest entry {name!r}")
        seen.add(name)
        if not fn.is_file() or hashlib.sha256(fn.read_bytes()).hexdigest() != digest:
            errors.append(name)
    if errors:
        raise SystemExit("Missing or changed files\n" + "\n".join(errors))
    print(f"Verified {len(seen)} files against SHA256SUMS.")


def check_log(project, path):
    source = (ROOT / project / "Lean" / "Check.lean").read_text("utf-8")
    expected = re.findall(r"^#print axioms\s+(\S+)", source, re.M)
    text = Path(path).read_text("utf-8-sig")
    reports = re.findall(
        r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text
    )
    if len(reports) != len(expected) or re.search(r"\b(?:error|warning)(?:\([^\n]*?\))?:", text):
        raise SystemExit(f"Check diagnostics and report count ({len(reports)}/{len(expected)}).")
    free = 0
    for requested, (name, raw) in zip(expected, reports):
        if not (name == requested or name.endswith("." + requested)):
            raise SystemExit(f"Unexpected declaration {name} for {requested}")
        deps = {x.strip() for x in raw.split(",") if x.strip()}
        if deps - STANDARD:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(deps - STANDARD)}")
        free += not deps
    print(f"{project} passed with {len(reports)} reports, {free} axiom-free.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", nargs=2, metavar=("PROJECT", "LOG"))
    args = parser.parse_args()
    check_files()
    if args.audit:
        if args.audit[0] not in PROJECTS:
            parser.error("Choose a project directory name from " + ", ".join(PROJECTS))
        check_log(*args.audit)
