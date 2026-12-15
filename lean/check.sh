#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./locked.sh bash -ec '
    lean --version
    lake build ZeroSlack
' 2>&1 | tee build.log.tmp
python3 - <<'PY' | tee -a build.log.tmp
import re
from pathlib import Path
src = Path("ZeroSlack.lean").read_text()
log = Path("build.log.tmp").read_text()
if re.search(r'\b(axiom|admit|sorry|sorryAx|native_decide|unsafe)\b', src):
    raise SystemExit("Unexpected proof escape")
expected = {"ZeroSlack."+x for x in re.findall(r"^theorem (\w+)", src, re.M)}
requests = set(re.findall(r"^#print axioms (ZeroSlack\.\w+)", src, re.M))
reports = dict(re.findall(r"'(ZeroSlack\.\w+)' depends on axioms:\s*\[([^\]]*)\]", log))
for name in re.findall(r"'(ZeroSlack\.\w+)' does not depend on any axioms", log):
    reports[name] = ""
if not expected or expected != requests or expected != set(reports):
    raise SystemExit(f"Check reports: {expected ^ set(reports)}, requests: {expected ^ requests}")
for name, deps in reports.items():
    unexpected = set(x.strip() for x in deps.split(",") if x.strip()) - {
        "propext", "Quot.sound", "Classical.choice"}
    if unexpected:
        raise SystemExit(f"Unexpected axioms in {name}: {unexpected}")
if re.search(r"(warning:|error[:(]|sorryAx)", log, re.I):
    raise SystemExit("Compiler diagnostic requires review")
print(f"PASS  {len(expected)} theorems, all axiom reports checked, standard axioms only.")
PY
mv build.log.tmp build.log
