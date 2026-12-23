#!/usr/bin/env python3
"""TRUSTED. Static scan of the solver's files. Deterministic; fails closed."""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
ALLOWED_TOP = {"Solution", "Solution.lean", "answer.json"}
ALLOWED_IMPORT = re.compile(
    r"^(Mathlib|stoch_to_det|Solution|Challenge\.A1|Challenge\.Structure|Init|Std|Lean|Batteries|Aesop|Qq|Plausible)(\.|$)")
# Escape hatches that can fake a proof, skip the kernel, or edit the environment.
FORBIDDEN = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bopaque\b", r"\bunsafe\b", r"\bpartial\b",
    r"native_decide", r"\bnative\b", r"ofReduceBool", r"ofReduceNat", r"implemented_by",
    r"\bextern\b", r"\binitialize\b", r"builtin_initialize", r"\brun_cmd\b", r"\brun_elab\b",
    r"\brun_meta\b", r"#eval", r"#exit", r"skipKernelTC", r"\bdebug\.", r"csimp",
    r"\baddDecl\b", r"\baddAndCompile\b", r"\bsetEnv\b", r"\bmodifyEnv\b", r"Environment",
    r"Kernel\.", r"\bnotation\b", r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b",
    r"namespace\s+A1Challenge", r"namespace\s+A1Structure", r"namespace\s+stoch_to_det",
    r"\bexport\b",
]
bad = []

lean_files = sorted(root.glob("Solution/**/*.lean"))
if (root / "Solution.lean").exists():
    lean_files.append(root / "Solution.lean")
if not (root / "Solution.lean").exists():
    bad.append("Solution.lean is missing")

for f in lean_files:
    text = f.read_text(encoding="utf-8")
    rel = f.relative_to(root)
    if any(ord(c) in (0x200B, 0x200C, 0x200D, 0x2060, 0xFEFF, 0x202E) for c in text):
        bad.append(f"{rel}: invisible or bidi control character")
    # strip comments before scanning keywords, but keep them for the import check
    body = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    body = re.sub(r"--[^\n]*", " ", body)
    if "/-" in body or "-/" in body:
        bad.append(f"{rel}: unbalanced or nested block comment")
    for pat in FORBIDDEN:
        for m in re.finditer(pat, body):
            line = body[: m.start()].count("\n") + 1
            bad.append(f"{rel}:{line}: forbidden `{m.group(0)}`")
    for m in re.finditer(r"^\s*import\s+(.+)$", body, flags=re.M):
        for mod in m.group(1).split():
            if not ALLOWED_IMPORT.match(mod):
                bad.append(f"{rel}: import not allowed: {mod}")

if bad:
    print("SCAN FAILED")
    print("\n".join(bad))
    sys.exit(1)
print(f"scan ok ({len(lean_files)} file(s))")
