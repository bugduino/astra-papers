"""Audit printed declarations separately from definitions of target propositions."""
from pathlib import Path
import re
modules = sorted(p.stem for p in Path("src").glob("Verify*.lean"))
source = "\n".join(Path(f"src/{name}.lean").read_text() for name in modules)
log = "\n".join(Path(f".build/{name}.log").read_text() for name in modules)
expected = re.findall(r"^#print axioms (\S+)$", source, flags=re.M)
seen = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for decl, deps in re.findall(r"'Candidate\.([^']+)' depends on axioms: \[([^\]]*)\]", log):
    names = {a.strip() for a in deps.split(",") if a.strip()}
    if not names <= allowed:
        raise SystemExit(f"Unexpected dependencies of {decl}: {names-allowed}")
    seen[decl] = names
for decl in re.findall(r"'Candidate\.([^']+)' does not depend on any axioms", log):
    seen[decl] = set()
if not expected or set(expected) != set(seen) or len(expected) != len(seen):
    raise SystemExit(f"Mismatch in proof audit: {sorted(set(expected)^set(seen))}")
print(f"Component proof audit passed for {len(seen)} declarations.")
print("Theorems 1.1 and 1.2 use two signed power estimates as hypotheses.")
print("The uniform one-circuit case of Theorem 1.3 assumes LargeMoving. See Sections 2–5.")
