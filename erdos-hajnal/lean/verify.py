#!/usr/bin/env python3
"""Build the project, check its axioms and statements, and replay the proofs."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
import urllib.request

BASE = Path(__file__).resolve().parent
REV = "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
URL = ("https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
       + REV + "/FormalConjectures/ErdosProblems/61.lean")
DIGEST = "06322fcf11799a088c3205d27d3bf97e47f9b4169e8cb769c84b2f40de858d44"
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
ROOTS = ["ErdosHajnal." + key for key in (
    "theorem_1_2", "conjecture_1_1_false", "rotation_fails", "rotation_fails_compl",
    "corollary_1_3_cycles", "corollary_1_3_trees", "no_polynomial_bound",
    "six_cycle_no_rotation", "six_cycle_and_S222", "six_cycle_fails", "S222_fails")]
ROOTS += ["LongHoles.main_theorem", "LongHoles.leaves_fails", "Six.literal_hexagon",
          "Six.elementary_six_cycle", "Six.integer_power", "Six.erdos_61_all_orders",
          "Six.S222_isTree", "Six.forest_not_eh", "Six.forest_not_polynomial",
          "Six.ErdosHajnal.biconvex", "Six.ErdosHajnal.vcDim_le"]


def run(*args, **kw):
    subprocess.run([str(a) for a in args], cwd=BASE, check=True, **kw)


def compare(source, temp):
    """Check the negation of the statement in Formal Conjectures, taken from the pinned file."""
    if source:
        data = source.read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=40) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("The reference file does not match the pinned version.")
    text = data.decode()
    header = text.split("module\n", 1)[0]
    definition = text[text.index("def IsErdosHajnalLowerBound"):].split("/--", 1)[0]
    statement = text.split("\ntheorem erdos_61 :", 1)[1].split(":= by", 1)[0].strip()
    driver = temp / "Match.lean"
    driver.write_text(header + "import ErdosHajnal\nopen Filter SimpleGraph Real\n"
                      "namespace Erdos61\n" + definition +
                      "theorem negative : ¬ (" + statement + ") :=\n"
                      "  ErdosHajnal.conjecture_1_1_false\n"
                      "#print axioms negative\nend Erdos61\n", encoding="utf-8")
    run("lake", "env", "lean", "-DwarningAsError=true", driver)
    print("The negation matches Formal Conjectures at", REV, flush=True)


def inspect_export(path):
    names = {0: ""}
    roots, axioms = set(), set()
    with path.open("rb") as stream:
        for line in stream:
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":', b'{"def":', b'{"opaque":')):
                continue
            entry = json.loads(line)
            if "in" in entry:
                p = entry.get("str", entry.get("num"))
                suffix = str(p.get("str", p.get("i")))
                prefix = names[p["pre"]]
                names[entry["in"]] = (prefix + "." if prefix else "") + suffix
                continue
            for key in ("thm", "axiom", "def", "opaque"):
                v = entry.get(key)
                if not isinstance(v, dict):
                    continue
                name = names[v["name"]]
                if v.get("isUnsafe") or v.get("safety") == "unsafe":
                    raise ValueError("Unsafe declaration " + name)
                if key == "axiom":
                    axioms.add(name)
                if key == "thm" and name in ROOTS:
                    roots.add(name)
    if roots != set(ROOTS) or axioms != AXIOMS:
        raise ValueError((sorted(set(ROOTS) - roots), sorted(axioms)))
    print(len(roots), "theorems exported. Axioms:", ", ".join(sorted(axioms)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="download the mathlib cache first")
    parser.add_argument("--source", type=Path, help="local copy of the pinned 61.lean")
    flags = parser.parse_args()
    if flags.cache:
        run("lake", "exe", "cache", "get")
    run("lake", "--wfail", "build")
    run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    with tempfile.TemporaryDirectory(prefix="erdos-hajnal-") as tmp:
        temp = Path(tmp)
        compare(flags.source, temp)
        proof = temp / "proof.jsonl"
        with proof.open("wb") as out:
            run("lake", "env", "leanexport", "ErdosHajnal", "--", *ROOTS, stdout=out)
        inspect_export(proof)
        run("lake", "env", "leanchecker", "--from-export", proof,
            env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"))
        print("leanchecker accepted the export.", flush=True)


if __name__ == "__main__":
    main()
