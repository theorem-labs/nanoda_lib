#!/usr/bin/env python3
"""Writes bad_recursor.export from honest.export: the export of ClosureInd.lean, with the type of `ClosureInd.I.rec`
changed so that its three minor premises take `T (b true)`, `T (c true)` and `T (c true)` where the recursor that
the inductive declaration makes takes `T (a true)`, `T (b true)` and `T (a true)`.

The first two changes are definitional equalities that the kernel accepts (`a_b`, `b_c`); the third is not
(`a true` is stuck on the opaque `acc1`), so a checker must refuse the recursor. A checker that answers each
comparison of the recursor's type from the union-find closure of the comparisons it already accepted would join
`a true` and `c true` and accept it.

    python3 craft.py   (in this directory)
"""
import json

raw = open("honest.export").read().splitlines()
lines = [json.loads(line) for line in raw]

names = {0: ""}
for d in lines:
    if "in" in d:
        part = d["str"] if "str" in d else d["num"]
        prefix = names[part["pre"]]
        piece = part["str"] if "str" in d else str(part["i"])
        names[d["in"]] = f"{prefix}.{piece}" if prefix else piece
name_id = {v: k for k, v in names.items()}

exprs = {d["ie"]: d for d in lines if "ie" in d}
next_id = max(exprs) + 1
added = []


def node(kind, body):
    global next_id
    for i, d in exprs.items():
        if kind in d and d[kind] == body:
            return i
    i, next_id = next_id, next_id + 1
    d = {kind: body, "ie": i}
    exprs[i] = d
    added.append(d)
    return i


def const(name):
    return node("const", {"name": name_id[name], "us": []})


def app(fn, arg):
    return node("app", {"arg": arg, "fn": fn})


def t_of(fn):
    return app(const("ClosureInd.T"), app(const(fn), const("Bool.true")))


def with_minor_field(pi, index, field):
    """`pi` with the field type of its `index`-th binder's type (a minor premise `(f : field) -> ...`) replaced."""
    d = exprs[pi]["forallE"]
    if index == 0:
        minor = exprs[d["type"]]["forallE"]
        new_minor = node("forallE", dict(minor, type=field))
        return node("forallE", dict(d, type=new_minor))
    return node("forallE", dict(d, body=with_minor_field(d["body"], index - 1, field)))


block = next(d for d in lines if "inductive" in d and any(names[r["name"]] == "ClosureInd.I.rec"
                                                         for r in d["inductive"]["recs"]))
rec = next(r for r in block["inductive"]["recs"] if names[r["name"]] == "ClosureInd.I.rec")
ty = rec["type"]
# Binder 0 is the motive; binders 1 to 3 are the minor premises of mk1, mk2 and mk3.
assert exprs[exprs[exprs[ty]["forallE"]["body"]]["forallE"]["type"]]["forallE"]["type"] == t_of("ClosureInd.a")
for index, fn in ((1, "ClosureInd.b"), (2, "ClosureInd.c"), (3, "ClosureInd.c")):
    ty = with_minor_field(ty, index, t_of(fn))
rec["type"] = ty

# The block moves to the end, after the new nodes, since `T (c true)` is first written for `b_c`, after the block.
with open("bad_recursor.export", "w") as f:
    for line, d in zip(raw, lines):
        if d is not block:
            f.write(line + "\n")
    for d in added + [block]:
        f.write(json.dumps(d, separators=(",", ":"), sort_keys=True) + "\n")
