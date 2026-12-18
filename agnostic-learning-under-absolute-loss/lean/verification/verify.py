"""Check this Lean project against the archived inputs and proof dependencies."""
from pathlib import Path
from hashlib import sha256
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
CHECKS = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def capture(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def check_sources():
    inputs = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        checksum, name = line.split("  ", 1)
        path = ROOT / name
        require(sha256(path.read_bytes()).hexdigest() == checksum, "Changed file " + name)
        if name.endswith(".lean") and not name.startswith("verification/"):
            inputs[name[:-5].replace("/", ".")] = path
    modules = (CHECKS / "Modules.txt").read_text().splitlines()
    require(sorted(inputs) == sorted(modules), "Unexpected project module list")
    for path in inputs.values():
        forbidden = r"\b(?:sorry|admit|sorryAx|axiom|postulate|unsafe|native_decide|extern|implemented_by|run_cmd|initialize|opaque|elab|macro)\b"
        require(not re.search(forbidden, path.read_text()), "Review " + path.name)
    return len(inputs)


def check_pins():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        dep = ROOT / manifest["packagesDir"] / pkg["name"]
        head = capture(dep, "git", "rev-parse", "HEAD")
        require(head == pkg["rev"], "Revision mismatch in " + pkg["name"])
        clean = not capture(dep, "git", "status", "--porcelain", "--untracked-files=no")
        require(clean, "Locally changed dependency " + pkg["name"])


def main():
    count = check_sources()
    version = capture(ROOT, "lean", "--version")
    require("version 4.19.0," in version and "6caaee842e94" in version, "Lean toolchain mismatch")
    print(version, flush=True)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    check_sources()
    check_pins()
    for path in sorted(CHECKS.glob("*.lean")):
        names = re.findall(r"^#print axioms (\S+)", path.read_text(), re.M)
        output = capture(ROOT, "lake", "env", "lean", "-DwarningAsError=true", str(path.relative_to(ROOT)))
        require("sorryAx" not in output and "error:" not in output, "Check failed in " + path.name)
        results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", output, re.M)
        require(len(results) == len(names) and names, "Missing audit output for " + path.name)
        for name, (actual, deps) in zip(names, results):
            require(actual == name or actual.endswith("." + name), "Wrong declaration " + actual)
            require({x.strip() for x in deps.split(",")} <= ALLOWED, "Unexpected axiom in " + actual)
        if path.name == "Audit.lean":
            require(f"Checked {count} modules," in output, "Missing project-level result")
        print(output, flush=True)


if __name__ == "__main__":
    main()
