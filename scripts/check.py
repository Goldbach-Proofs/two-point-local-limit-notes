"""Check the inventory and enforce the 14-target axiom policy. Run with lake env python."""
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "verification"


def check_order():
    modules = json.loads((ROOT / "sources.json").read_bytes())["modules"]
    seen = set()
    for name in (VERIFY / "modules.txt").read_text(encoding="utf-8").splitlines():
        if name in seen or name not in modules or not seen.issuperset(modules[name]["imports"]):
            raise SystemExit(f"Invalid replay entry or dependency order at {name}")
        seen.add(name)
    if seen != set(modules) or len(seen) != 369:
        raise SystemExit("Incomplete replay order")


def check_axioms():
    expected = json.loads((VERIFY / "axioms.json").read_bytes())
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if len(expected) != 14 or any(set(a) != allowed for a in expected.values()):
        raise SystemExit("Unexpected axiom policy")
    driver = (VERIFY / "Replay.lean").read_text(encoding="utf-8")
    names = re.findall(r"\x60([A-Za-z0-9_.]+)", driver.split("for t in [")[-1])
    if names != list(expected):
        raise SystemExit("Replay target list differs from the audit")
    result = subprocess.run(["lean", "--trust=0", "Audit.lean"], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    print(result.stdout, end="")
    result.check_returncode()
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    actual = {name: {x.strip() for x in text.split(",")} for name, text in rows}
    if len(rows) != len(expected) or actual != {n: set(a) for n, a in expected.items()}:
        raise SystemExit("Mismatch in the imported targets or their axioms")
    print("OK: 369 modules in dependency order, 14 targets, only the three standard axioms.")


if __name__ == "__main__":
    check_order()
    check_axioms()
