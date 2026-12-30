"""Replay all modules in the Lean kernel and check the axioms behind LowRank.lean.
Run after `lake build`.
"""
from pathlib import Path
import re
import subprocess
import tomllib

root = Path(__file__).resolve().parents[1]
permitted = {"propext", "Classical.choice", "Quot.sound"}
modules = tomllib.loads((root / "lakefile.toml").read_text("utf-8"))["lean_lib"][0]["roots"]
sources = {p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
           for p in root.rglob("*.lean") if ".lake" not in p.parts}
if sources != set(modules) or len(set(modules)) != len(modules):
    raise SystemExit("List every Lean file exactly once in lakefile.toml")
for m in modules:
    text = (root / (m.replace(".", "/") + ".lean")).read_text("utf-8")
    bad = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|elab|extern|"
                    r"implemented_by|opaque|set_option)\b", text)
    if bad:
        raise SystemExit(f"Review {bad[0]!r} in {m}")
names = ["LowRank." + n for n in re.findall(r"^theorem (\S+)", (root / "LowRank.lean").read_text("utf-8"), re.M)]
main = {"rank_five", "merge_class", "lift_short", "quotient_rank_five", "smallest_counterexample"}
if not {"LowRank." + n for n in main} <= set(names):
    raise SystemExit("A main theorem is missing")
subprocess.run(["lake", "env", "leanchecker", *modules], cwd=root, check=True)
print("Kernel replay of", len(modules), "modules passed.")
query = "import LowRank\n" + "".join(f"#check @{n}\n#print axioms {n}\n" for n in names)
p = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=query.encode(),
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
out = p.stdout.decode("utf-8", "replace")
print(out)
if p.returncode:
    raise SystemExit(p.returncode)
seen = {n: {d.strip() for d in deps.split(",") if d.strip()}
        for n, deps in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.M)}
seen.update({n: set() for n in re.findall(r"^'([^']+)' does not depend on any axioms", out, re.M)})
if set(seen) != set(names) or any(d - permitted for d in seen.values()):
    raise SystemExit("Unexpected axiom or missing theorem")
print(len(names), "theorems use only", ", ".join(sorted(permitted)))
