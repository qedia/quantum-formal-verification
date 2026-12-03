#!/usr/bin/env python3
"""Count the local source supporting QEDIA's paper endpoints.

Counts declaration-level Spec/Proof lines, excluding comments and blanks.
Reports go to stdout; no generated file is kept in the repository. See docs/QEDIA_METRICS.md for scope and interpretation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
FRAMEWORK_ROOTS = [
    "Qhl.Logic.Source.RulesSoundness", "Qhl.Logic.Source.TensorFrame",
    "Qhl.Dirac.Order", "Qhl.Dirac.WFInstances", "Qhl.Dirac.ONB",
    "Qhl.Register.Dirac",
]
EXAMPLE_ROOTS = [
    "BellStateTriple", "ParallelHadamardTriple", "QFTComplete",
    "InverseQFTClassicalTriple", "QPEClassicalTriple", "ClusterStateTriple",
    "BoundedRUSTriple", "TrotterTFIMClassicalTriple", "BKTransformPartialTriple",
    "HubbardLCUCoherentInitialized", "HubbardWalkTriple",
]
GROUPS = {
    "Foundations": "Foundations", "HSpace": "Hilbert spaces and operators",
    "Register": "Multi-qubit states and operators", "Gate": "Gates",
    "Dirac": "Dirac notation", "SuperOp": "Superoperators",
    "Program": "Programs", "History": "Semantics",
    "Logic": "Specification and proof support", "Syntax": "Specification and proof support",
    "Tactic": "Tactics",
}
EXAMPLES = [
    ("Bell", "Bell-state preparation"),
    ("ParallelHadamard", "Parallel Hadamard"),
    ("QFT", "Quantum Fourier transform"),
    ("InverseQFT", "Inverse QFT"),
    ("QPE", "Quantum phase estimation"),
    ("ClusterState", "Cluster-state preparation"),
    ("BoundedRUS", "Repeat-until-success"), ("RUS", "Repeat-until-success"),
    ("Trotter", "Trotter product formula (TFIM)"),
    ("BKTransform", "Bravyi--Kitaev transformation"),
    ("HubbardLCU", "Fermi--Hubbard LCU block encoding"),
    ("HubbardHamiltonian", "Fermi--Hubbard quantum walk"),
    ("HubbardWalk", "Fermi--Hubbard quantum walk"),
]


# Declaration-level convention from the earlier QHL scripts/leanwc.py.
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|unsafe|partial)\s+)*"
    r"(theorem|lemma|example|instance|def|abbrev|structure|inductive|class|axiom)\b")
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"


def code_lines(source):
    """Mask nested comments and string contents, retaining physical line positions.

    Strings remain code, but their contents cannot start comments, declarations
    or assignments. Lean quoted identifiers are similarly protected.
    """
    depth, quoted, escaped = 0, None, False
    for raw in source.splitlines():
        out, i = [], 0
        while i < len(raw):
            if depth:
                if raw.startswith("/-", i):
                    depth += 1
                    out.extend("  ")
                    i += 2
                elif raw.startswith("-/", i):
                    depth -= 1
                    out.extend("  ")
                    i += 2
                else:
                    out.append(" ")
                    i += 1
            elif quoted:
                ch = raw[i]
                out.append("x")
                if escaped:
                    escaped = False
                elif quoted == '"' and ch == "\\":
                    escaped = True
                elif ch == quoted:
                    quoted = None
                i += 1
            elif raw.startswith("--", i):
                break
            elif raw.startswith("/-", i):
                depth = 1
                out.extend("  ")
                i += 2
            elif raw[i] in ('"', '«'):
                quoted = '»' if raw[i] == '«' else '"'
                out.append("x")
                i += 1
            else:
                out.append(raw[i])
                i += 1
        yield raw, "".join(out)
    if depth or quoted:
        raise ValueError("Unterminated comment, string or quoted identifier")


def classify(source):
    """Partition physical lines using the documented declaration-level policy."""
    counts = dict(spec=0, proof=0, comments=0, blank=0)
    mode, kind, indent, brackets, pending = "top", None, 0, 0, False
    for raw, code in code_lines(source):
        if not raw.strip():
            counts["blank"] += 1
            continue
        if not code.strip():
            counts["comments"] += 1
            continue
        level = len(code) - len(code.lstrip())
        if mode != "top" and level <= indent:
            mode, pending = "top", False
        if mode == "top":
            match = DECL_RE.match(code.lstrip())
            if match and match[1] in {"theorem", "lemma", "example", "instance"}:
                kind, indent, brackets, mode = match[1], level, 0, "head"
            else:
                counts["spec"] += 1
                continue
        if mode == "head":
            counts["spec"] += 1
            i = 0
            while i < len(code):
                if code[i] in OPEN:
                    brackets += 1
                elif code[i] in CLOSE:
                    brackets -= 1
                elif not brackets and code.startswith(":=", i):
                    rest = code[i + 2:].strip()
                    pending = kind == "instance" and not rest
                    is_proof = kind != "instance" or not rest or re.match(r"by\b", rest)
                    mode = "proof" if is_proof else "top"
                    break
                i += 1
        else:
            if pending:
                pending = False
                if not re.match(r"by\b", code.lstrip()):
                    mode = "top"
            counts["proof" if mode == "proof" else "spec"] += 1
    return counts


def self_check():
    source = '''/- outer /- nested -/ comment -/
namespace N
  theorem term (h : True) : True :=
    h -- term proof
  theorem one : True := by trivial
  def data : { n : Nat // n = n } :=
    ⟨0, by rfl⟩
  instance : Inhabited Nat := by
    exact ⟨0⟩
  instance : Inhabited Bool :=
    ⟨false⟩
  def text := "-- /- := by \\"quoted\\""
end N
'''
    expected = dict(spec=10, proof=2, comments=1, blank=0)
    assert classify(source) == expected, (classify(source), expected)


def imports(source):
    """Read the initial import header, respecting nested Lean comments."""
    for _, code in code_lines(source):
        text = code.strip()
        if not text or text in {"prelude", "module"}:
            continue
        match = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(.+)", text)
        if not match:
            break
        for module in match[1].split():
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", module):
                raise ValueError(f"Unsupported import header: {text}")
            yield module


def group(path):
    parts = path.parts
    if parts[1] == "Examples":
        for prefix, label in EXAMPLES:
            if path.stem.startswith(prefix):
                return "examples", label
        return "examples", "Other imported example support"
    if parts[1] not in GROUPS:
        raise ValueError(f"Unclassified QEDIA dependency: {path}")
    return "library", GROUPS[parts[1]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--files", action="store_true", help="include the exact file manifest")
    parser.add_argument("--self-check", action="store_true", help="check representative lexical cases and exit")
    args = parser.parse_args()
    if args.self_check:
        self_check()
        print("Spec/Proof classifier self-check passed")
        return
    roots = FRAMEWORK_ROOTS + ["Qhl.Examples." + name for name in EXAMPLE_ROOTS]
    todo, sources = list(roots), {}
    while todo:
        module = todo.pop()
        if module in sources:
            continue
        path = Path(*module.split(".")).with_suffix(".lean")
        source = (ROOT / path).read_bytes()
        sources[module] = (path, source)
        todo.extend(m for m in imports(source.decode()) if m.startswith("Qhl."))
    counts, files, digest = {}, [], hashlib.sha256()
    for path, source in sorted(sources.values()):
        section, label = group(path)
        measured = classify(source.decode())
        assert sum(measured.values()) == len(source.decode().splitlines()), path
        measured["lines"] = measured["spec"] + measured["proof"]
        entry = counts.setdefault(section, {}).setdefault(label, {"files": 0, **dict.fromkeys(measured, 0)})
        entry["files"] += 1
        for key, value in measured.items():
            entry[key] += value
        digest.update(str(path).encode() + b"\0" + source + b"\0")
        files.append({"path": str(path), "section": section, "group": label, **measured})
    result = {
        "policy": "leanwc-declaration-v1",
        "method": "Unique local import closure; declaration-level Spec/Proof; comments/blanks excluded",
        "source_sha256": digest.hexdigest(), "roots": roots, "groups": counts,
        "totals": {"files": len(files), **{k: sum(f[k] for f in files)
            for k in ("spec", "proof", "lines", "comments", "blank")}},
    }
    if args.files:
        result["files"] = files
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
