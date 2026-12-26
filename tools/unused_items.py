#!/usr/bin/env python3
"""Write docs/unused-items.json: the items of the progress tree that the main theorems do not use.

The main theorems are `route_1_1` (Proof.Route) and `hurry_1_1` (Proof.HurryMusic) of the private
project (`proofProject` of smbrta.json). A small Lean program (run with `leanman check` in that
project) collects every constant that they use, directly or through other constants, and lists the
theorems of each module `Theorems.*` with two marks: "top" (no other declaration of its own module
uses it) and "used" (the main theorems use it).

An item of the tree is decided as follows.
  1. The items under OFF_ROUTE are off the route: the main theorems take that part from another item.
  2. FORCE_USED: items whose tree line names an assumption by another name than the Lean field.
  3. A ✅ item whose page is `<stage>/<label>-<Name>.md` with a module `Theorems.<Name>`: it is used
     when a top theorem of the module is used. Otherwise it is "unused", or "not joined yet"
     when its row in the stage's table says that no field changed or that something remains.
  4. A 🚨 item is kept (it is still to be proved), except under 1.
  5. An item that 2–4 do not decide is "unused" when its nearest decided ancestor is.
     Otherwise it is kept.
The burn-up page (tools/make_burnup.py) can leave the "unused" items out of its counts.

Usage (from the repository): python3 tools/unused_items.py [--config smbrta.json] [--out PATH]
"""
import argparse, collections, datetime, glob, json, os, re, subprocess, sys, tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, 'tools'))
import smbrta_config

ROOTS = ['route_1_1', 'hurry_1_1']
IMPORTS = ['Proof.Route', 'Proof.HurryMusic']
OFF_ROUTE = {
    '1-1-b-4': 'exactly 91 frames; route_1_1 takes part b from 1-1-b-3 (at least 91 counted frames)',
    '1-1-d-4': 'exactly 282 frames; route_1_1 takes part d from 1-1-d-3 (at least 282 counted frames)',
}
FORCE_USED = {
    '1-1-a-5-8': 'the tree names `GainBound`; the field of route_1_1 is `fr` (TopSpeed.Frame)',
}
WIRED_LATER = re.compile(r'no field changed|not used by the route yet|\bremain')

LEAN = r'''import Lean
__IMPORTS__
open Lean

def ourMod (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    let r := m.getRoot
    if r == `Theorems || r == `Smbrta || r == `Proof || r == `Config then some m else none
  | none => none

def reach (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  for _ in [0:100000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if (ourMod env n).isNone then continue
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut ds := ci.getUsedConstantsAsSet.toList
        match ci with
        | .inductInfo v => ds := ds ++ v.ctors
        | _ => pure ()
        for d in ds do
          if !seen.contains d then todo := d :: todo
  return seen

def internalish (n : Name) : Bool :=
  n.isInternal || n.components.any (fun c => let s := c.toString
    s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" || s == "eq_def"
    || s == "sizeOf_spec" || s == "injEq" || s == "inj")

#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let seen := reach env [__ROOTS__]
  let mut usedIn : NameSet := {}
  let mut thms : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    match ourMod env n with
    | some m =>
      if m.getRoot != `Theorems then continue
      for d in ci.getUsedConstantsAsSet.toList do
        if d != n && ourMod env d == some m then usedIn := usedIn.insert d
      match ci with
      | .thmInfo _ => if !internalish n then thms := thms.push (m, n)
      | _ => pure ()
    | none => pure ()
  let mut out := ""
  for (m, t) in thms do
    out := out ++ s!"{m}\t{t}\t{if usedIn.contains t then 0 else 1}\t{if seen.contains t then 1 else 0}\n"
  IO.FS.writeFile "__OUT__" out
'''


def tree(readme):
    sec = re.search(r'^## Progress.*?$(.*?)(?=^## |\Z)', readme, re.M | re.S).group(1)
    return [(m.group(2), m.group(1)) for m in re.finditer(r'^\s*- (✅|🚨) ([0-9][0-9a-z-]*)', sec, re.M)]


def pages():
    out = {}
    for f in glob.glob(os.path.join(REPO, '*', '*.md')):
        b = os.path.basename(f)
        if b.endswith('-ja.md') or b.startswith('README'):
            continue
        m = re.match(r'^([0-9a-z]+(?:-[0-9a-z]+)*?)-([A-Z][A-Za-z0-9]*)\.md$', b)
        if m:
            out[os.path.basename(os.path.dirname(f)) + '-' + m.group(1)] = m.group(2)
    return out


def cells():
    out = {}
    for f in glob.glob(os.path.join(REPO, '*', 'README.md')):
        for line in open(f, encoding='utf-8'):
            m = re.match(r'^\| ([0-9]-[0-9]-[0-9a-z-]+) \|', line)
            if m:
                out[m.group(1)] = line.rsplit('|', 2)[-2].strip()
    return out


def theorems(project):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'thms.tsv')
        src = (LEAN.replace('__IMPORTS__', '\n'.join('import ' + m for m in IMPORTS))
               .replace('__ROOTS__', ', '.join('`' + r for r in ROOTS)).replace('__OUT__', out))
        f = os.path.join(d, 'UnusedItems.lean')
        open(f, 'w').write(src)
        r = subprocess.run(['leanman', 'check', '-m', 'unused-items', '-C', project, f])
        if r.returncode != 0 or not os.path.exists(out):
            sys.exit(f'leanman check failed (exit {r.returncode})')
        rows = [l.rstrip('\n').split('\t') for l in open(out)]
    top = collections.defaultdict(bool)
    for m, t, is_top, used in rows:
        if is_top == '1' and used == '1':
            top[m] = True
    return top


def classify(items, top, page, cell):
    marks = dict(items)
    dec = {}
    for label, mark in items:
        off = [k for k in OFF_ROUTE if label == k or label.startswith(k + '-')]
        if off:
            dec[label] = ('unused', 'off the route: ' + OFF_ROUTE[off[0]])
        elif label in FORCE_USED:
            dec[label] = ('used', FORCE_USED[label])
        elif mark == '✅' and label in page and os.path.exists(os.path.join(REPO, 'Theorems', page[label] + '.lean')):
            mod = 'Theorems.' + page[label]
            if top[mod]:
                dec[label] = ('used', '')
            elif WIRED_LATER.search(cell.get(label, '')):
                dec[label] = ('not joined yet', f'no top theorem of {mod} is used; its row says that something is still to be joined')
            else:
                dec[label] = ('unused', f'no top theorem of {mod} is used')
    for label, mark in sorted(items, key=lambda q: q[0].count('-')):
        if label in dec:
            continue
        p = label.rsplit('-', 1)[0]
        while p in marks and p not in dec:
            p = p.rsplit('-', 1)[0]
        if p in dec and dec[p][0] == 'unused':
            dec[label] = ('unused', 'under ' + p)
    return dec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--config')
    ap.add_argument('--out', default=os.path.join(REPO, 'docs', 'unused-items.json'))
    a = ap.parse_args()
    path = smbrta_config.load(a.config)
    items = tree(open(os.path.join(REPO, 'README.md'), encoding='utf-8').read())
    top = theorems(path('proofProject'))
    dec = classify(items, top, pages(), cells())
    marks = dict(items)
    rows = [{'label': l, 'mark': marks[l], 'kind': k, 'why': w} for l, (k, w) in dec.items() if k != 'used']
    rows.sort(key=lambda r: [(0, int(x), '') if x.isdigit() else (1, 0, x) for x in r['label'].split('-')])
    data = {
        'generated': datetime.datetime.now().astimezone().strftime('%Y-%m-%d %H:%M %z'),
        'roots': ROOTS,
        'items': rows,
    }
    with open(a.out, 'w', encoding='utf-8') as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
        f.write('\n')
    c = collections.Counter((r['kind'], r['mark']) for r in rows)
    print(f'{a.out}: ' + ', '.join(f'{k} {m} {n}' for (k, m), n in sorted(c.items())))


if __name__ == '__main__':
    main()
