#!/usr/bin/env python3
"""Write docs/burnup.html: the progress of the tree in README.md, over the commits.

For every commit that changed README.md, and for the working tree if its README.md
differs from HEAD, it counts in the "## Progress" section:
  - scope : the tree's items (lines "- ✅ ..." or "- 🚨 ...")
  - done  : the items marked ✅
  - open  : the items marked 🚨
  - names : the distinct names in "(assumed: `a`, `b`, ...)" on the item lines
            (None before the tree listed them)
and the same four counts without the items that docs/unused-items.json marks "unused"
(written by tools/unused_items.py; the main theorems do not use those items). For the last
README.md it also counts the items of each part (the label's first three fields; `0-0` alone).

The page shows: the share proved and the counts now; the tree per day, stacked (proved, open,
not used); the open items over the commits; the items added and proved per week; each part now.
It is in English and Japanese (button, or `burnup.html#ja` / `#en`). It needs no server: the
data is written into the page, and plotly.js is read from docs/vendor/plotly/ by a relative path.

Usage (from the repository): python3 tools/make_burnup.py [--out PATH]
"""
import argparse, datetime, json, os, re, subprocess

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ITEM = re.compile(r'^\s*- (✅|🚨)', re.M)
LABEL = re.compile(r'^\s*- (?:✅|🚨) ([0-9][0-9a-z-]*)')
MARKLABEL = re.compile(r'^\s*- (✅|🚨) ([0-9][0-9a-z-]*)?')
SECTION = re.compile(r'^## Progress.*?$(.*?)(?=^## |\Z)', re.M | re.S)
ASSUMED = re.compile(r'\(assumed: ([^)]*)\)')


def count1(t, lines):
    marks = [ITEM.match(l).group(1) for l in lines]
    done = marks.count('✅')
    names = None
    if '(assumed:' in t:
        names = len({n for l in lines for a in ASSUMED.findall(l) for n in re.findall(r'`([^`]+)`', a)})
    return {'scope': len(marks), 'done': done, 'open': len(marks) - done, 'names': names}


def count(readme, gone=frozenset()):
    m = SECTION.search(readme)
    if not m:
        return None
    t = m.group(1)
    lines = [l for l in t.splitlines() if ITEM.match(l)]
    c = count1(t, lines)
    kept = [l for l in lines if not (LABEL.match(l) and LABEL.match(l).group(1) in gone)]
    c.update({k + 'N': v for k, v in count1(t, kept).items()})
    c['unused'] = c['scope'] - c['scopeN']
    return c


def part_of(label):
    return '0-0' if label.startswith('0-0') else '-'.join(label.split('-')[:3])


def parts(readme, gone=frozenset()):
    """the items of each part: proved and open among the used ones, and the unused ones"""
    m = SECTION.search(readme)
    out = {}
    for l in m.group(1).splitlines() if m else []:
        x = MARKLABEL.match(l)
        if not x or not x.group(2):
            continue
        r = out.setdefault(part_of(x.group(2)), {'done': 0, 'open': 0, 'unused': 0})
        r['unused' if x.group(2) in gone else 'done' if x.group(1) == '✅' else 'open'] += 1
    return [{'key': k, **out[k]} for k in sorted(out, key=lambda k: (k == '0-0', k))]


def unused():
    f = os.path.join(REPO, 'docs', 'unused-items.json')
    return json.load(open(f, encoding='utf-8')) if os.path.exists(f) else None


def git(*args):
    return subprocess.run(['git', '-C', REPO, *args], capture_output=True, text=True, check=True).stdout


def points(gone):
    pts = []
    for line in git('log', '--reverse', '--format=%H%x09%aI%x09%s', '--', 'README.md').splitlines():
        h, date, subject = line.split('\t', 2)
        c = count(git('show', h + ':README.md'), gone)
        if c:
            pts.append({'date': date, 'commit': h[:7], 'subject': subject, **c})
    path = os.path.join(REPO, 'README.md')
    work = open(path, encoding='utf-8').read()
    if work != git('show', 'HEAD:README.md'):
        c = count(work, gone)
        if c:
            mtime = datetime.datetime.fromtimestamp(os.path.getmtime(path)).astimezone()
            pts.append({'date': mtime.isoformat(timespec='seconds'), 'commit': None, 'subject': None, **c})
    return pts, parts(work, gone)


PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>smb-rta-lean 1-1: progress</title>
<style>
:root {
  color-scheme: light;
  --page: #f9f9f9; --surface: #ffffff; --ink: #191919; --ink2: #666666;
  --grid: #e7e7e7; --axis: #c2c2c2; --ring: rgba(11,11,11,0.10);
  --done: #257de0; --open: #f47230; --added: #00b894; --unused: #c4c4c4; --names: #8a8a8a;
  --track: #cce3fd; --good: #006c10;
}
@media (prefers-color-scheme: dark) {
  :root:where(:not([data-theme="light"])) {
    color-scheme: dark;
    --page: #0b0b0b; --surface: #191919; --ink: #efefef; --ink2: #9c9c9c;
    --grid: #303030; --axis: #474747; --ring: rgba(255,255,255,0.10);
    --done: #338ced; --open: #e76624; --added: #00a888; --unused: #4d4d4d; --names: #7d7d7d;
    --track: #0e3d7e; --good: #53c556;
  }
}
:root[data-theme="dark"] {
  color-scheme: dark;
  --page: #0b0b0b; --surface: #191919; --ink: #efefef; --ink2: #9c9c9c;
  --grid: #303030; --axis: #474747; --ring: rgba(255,255,255,0.10);
  --done: #338ced; --open: #e76624; --added: #00a888; --unused: #4d4d4d; --names: #7d7d7d;
  --track: #0e3d7e; --good: #53c556;
}
body { margin: 0; background: var(--page); color: var(--ink);
  font-family: system-ui, -apple-system, "Segoe UI", sans-serif; }
main { max-width: 1180px; margin: 0 auto; padding: 24px 20px 48px; }
header { display: flex; justify-content: space-between; align-items: flex-start; gap: 16px; flex-wrap: wrap; }
.buttons { display: flex; gap: 8px; flex-shrink: 0; }
h1 { font-size: 22px; margin: 0 0 4px; }
h2 { font-size: 16px; margin: 0 0 2px; }
.sub { color: var(--ink2); font-size: 13px; margin: 0; line-height: 1.5; }
button { font: inherit; font-size: 13px; color: var(--ink); background: var(--surface);
  border: 1px solid var(--ring); border-radius: 8px; padding: 6px 10px; cursor: pointer; }
.kpis { display: grid; grid-template-columns: minmax(260px, 1.4fr) repeat(auto-fit, minmax(170px, 1fr)); gap: 12px; margin: 20px 0 16px; }
.tile { background: var(--surface); border: 1px solid var(--ring); border-radius: 12px; padding: 12px 14px; }
.tile .label { color: var(--ink2); font-size: 13px; display: flex; align-items: center; gap: 6px; }
.key { width: 10px; height: 10px; border-radius: 3px; display: inline-block; flex-shrink: 0; }
.key.line { width: 14px; height: 3px; border-radius: 2px; }
.tile .value { font-size: 28px; font-weight: 600; margin-top: 2px; }
.tile.hero .value { font-size: 48px; line-height: 1.1; }
.tile .detail { color: var(--ink2); font-size: 12px; margin-top: 2px; }
.tile .detail.good { color: var(--good); }
.meter { height: 8px; border-radius: 4px; background: var(--track); margin-top: 10px; overflow: hidden; }
.meter span { display: block; height: 100%; background: var(--done); border-radius: 4px; }
.card { background: var(--surface); border: 1px solid var(--ring); border-radius: 12px; padding: 16px 16px 8px; margin-bottom: 16px; }
.pair { display: grid; grid-template-columns: repeat(auto-fit, minmax(440px, 1fr)); gap: 16px; }
.pair .card { margin-bottom: 16px; }
.chart { width: 100%; }
.legend { display: flex; flex-wrap: wrap; gap: 16px; color: var(--ink2); font-size: 12px; margin: 10px 0 6px; }
.legend span { display: inline-flex; align-items: center; gap: 6px; }
.parts { margin-top: 8px; }
.prow { display: grid; grid-template-columns: minmax(220px, 2fr) minmax(160px, 3fr) 64px; gap: 6px 16px; align-items: center;
  padding: 9px 0; border-bottom: 1px solid var(--grid); }
.prow:last-child { border-bottom: none; }
.pname { font-size: 14px; }
.pname .pdesc { display: block; color: var(--ink2); font-size: 12px; margin-top: 1px; }
.pname .pcount { display: block; color: var(--ink2); font-size: 12px; margin-top: 1px; font-variant-numeric: tabular-nums; }
.pbar { display: flex; gap: 2px; height: 8px; outline-offset: 3px; }
.pbar span { border-radius: 4px; min-width: 3px; }
.pfig { text-align: right; font-size: 15px; font-weight: 600; font-variant-numeric: tabular-nums; }
@media (max-width: 640px) {
  .prow { grid-template-columns: 1fr 56px; }
  .pname { grid-column: 1 / -1; }
  .kpis { grid-template-columns: 1fr 1fr; }
  .tile.hero { grid-column: 1 / -1; }
  .pair { grid-template-columns: 1fr; }
}
.notes { color: var(--ink2); font-size: 13px; line-height: 1.6; }
details { margin-top: 12px; }
summary { cursor: pointer; color: var(--ink); font-size: 14px; }
table { border-collapse: collapse; width: 100%; font-size: 12px; margin-top: 8px; }
th, td { text-align: left; padding: 4px 8px; border-bottom: 1px solid var(--grid); vertical-align: top; }
td.n, th.n { text-align: right; font-variant-numeric: tabular-nums; }
th { color: var(--ink2); font-weight: 500; position: sticky; top: 0; background: var(--surface); }
.tablewrap { max-height: 480px; overflow: auto; }
</style>
</head>
<body>
<main>
<header>
  <div>
    <h1 data-t="title"></h1>
    <p class="sub" data-t="sub"></p>
  </div>
  <div class="buttons">
    <button id="lang" type="button"></button>
    <button id="theme" type="button"></button>
  </div>
</header>

<section class="kpis" id="kpis"></section>

<section class="card">
  <h2 data-t="c1"></h2>
  <p class="sub" data-t="c1sub"></p>
  <div class="chart" id="tree"></div>
</section>

<div class="pair">
  <section class="card">
    <h2 data-t="c2"></h2>
    <p class="sub" data-t="c2sub"></p>
    <div class="chart" id="down"></div>
  </section>
  <section class="card">
    <h2 data-t="c3"></h2>
    <p class="sub" data-t="c3sub"></p>
    <div class="chart" id="weeks"></div>
  </section>
</div>

<section class="card">
  <h2 data-t="c4"></h2>
  <p class="sub" data-t="c4sub"></p>
  <div class="legend" id="partsLegend"></div>
  <div class="parts" id="parts"></div>
</section>

<section class="notes">
  <p data-t="notes"></p>
  <details>
    <summary data-t="table"></summary>
    <div class="tablewrap"><table id="table"></table></div>
  </details>
  <details>
    <summary data-t="weekTable"></summary>
    <div class="tablewrap"><table id="weekTable"></table></div>
  </details>
  <details id="unusedbox">
    <summary data-t="unusedSum"></summary>
    <p data-t="unusedRule"></p>
    <div class="tablewrap"><table id="unused"></table></div>
  </details>
</section>
</main>

<script src="vendor/plotly/plotly-basic.min.js"></script>
<script>
const DATA = __DATA__;
const PARTS = __PARTS__;
const UNUSED = __UNUSED__;
const GENERATED = '__GENERATED__';
const NOW = __NOW__;  // when the page was generated (ms)

const TEXT = {
  en: {
    title: '1-1 proof: progress',
    sub: `The items of the progress tree in README.md, at every commit that changed README.md. An item is a proposition to prove. Generated ${GENERATED}.`,
    share: 'Proved, of the items the main theorems use', shareOf: (d, u) => `${d} of ${u} items`,
    done: 'Proved ✅', open: 'Not proved yet 🚨', unused: 'Not used by the main theorems', names: 'Assumed names', tree: 'Whole tree',
    added: 'Added to the tree', proved: 'Marked ✅',
    unusedOf: (d, o) => `✅ ${d} · 🚨 ${o}; not in the other counts`,
    delta: (d, date) => `${d} since ${date}`,
    c1: 'The tree, day by day',
    c1sub: 'The state at the end of each day. From the bottom: the proved items and the open items that the main theorems use, then the items they do not use. The height of a bar is the whole tree.',
    c2: 'Burn-down: what is not proved yet',
    c2sub: 'The 🚨 items that the main theorems use, at every commit; and the distinct names in the tree’s “(assumed: …)”, listed from 11/24.',
    c3: 'Items per week',
    c3sub: 'The change in a week (Monday to Sunday) of the items the main theorems use. When the two bars are equal, the open count stays where it was.',
    c4: 'By part',
    c4sub: 'Each part’s items now. The figure is the share proved of the items the main theorems use.',
    itemsOf: n => `${n} items`, commits: n => n === 1 ? '1 commit' : `${n} commits`, noCommit: 'no commit',
    partCount: (d, o, u) => `✅ ${d} · 🚨 ${o}` + (u ? ` · not used ${u}` : ''),
    parts: {
      '1-1-0': 'Part 0: the whole stage',
      '1-1-a': 'Part a: frames 0 → 368, from the start to the vertical pipe',
      '1-1-b': 'Part b: frames 368 → 459, the vertical pipe to the bonus room',
      '1-1-c': 'Part c: frames 459 → 570, the bonus room to the side pipe',
      '1-1-d': 'Part d: frames 570 → 852, the side pipe to control above ground',
      '1-1-e': 'Part e: frames 852 → 1085, running to the flag',
      '1-1-f': 'Part f: frames 1085 → 1218, the pole and the castle',
      '1-1-g': 'Part g: frames 1218 → 1748, the castle to the start of 1-2',
      '0-0': 'What several stages share',
    },
    week: (a, b, part) => `${a}–${b}` + (part ? ' (so far)' : ''),
    notes: 'How it counts: in the “## Progress” section of README.md, a line that begins with “- ✅” or “- 🚨” is one item (folded lines too). '
      + 'Items are added when a proposition is split into smaller ones or when a new proposition is found to be needed. '
      + 'The same items count as “not used by the main theorems” at every commit: the list at the bottom, decided on the last commit. '
      + 'A point marked “working tree” is the README.md at the time the page was generated, before it was in a commit.',
    table: 'Every commit, as a table',
    head: ['Date', 'Commit', '✅', '🚨', 'Not used', 'Whole tree', 'Assumed names', 'Message'],
    weekTable: 'Every week, as a table',
    weekHead: ['Week', 'Added to the tree', 'Marked ✅', '🚨 at the end'],
    unusedSum: 'The items left out, and the items not joined yet',
    unusedRule: 'An item is “not used” when the proofs of the main theorems route_1_1 and hurry_1_1 do not use it: for a ✅ item with its own theorem file, no top theorem of that file (one that no other declaration of the file uses) is used by them, directly or through other theorems; '
      + 'the items under 1-1-b-4 and 1-1-d-4 are off the route, because route_1_1 takes parts b and d from 1-1-b-3 and 1-1-d-3; an item under an unused item is not used either. '
      + 'A ✅ item whose table row says that something is still to be joined is “not joined yet” and is still counted. The unused items are of four sorts: facts about the listed start states that the general theorem does not need, old versions that later items replaced, the stronger claims off the route, and a few steps toward an open item.  🚨 items are counted except off the route. Items that these rules do not decide are counted. Made by tools/unused_items.py on ',
    unusedHead: ['Item', '', 'Kind', 'Why'],
    kinds: { 'unused': 'not used by the main theorems (left out)', 'not joined yet': 'not joined yet (counted)' },
    worktree: 'working tree', worktreeMsg: 'README.md before its commit',
    themes: { auto: 'Theme: auto', light: 'Theme: light', dark: 'Theme: dark' },
    other: '日本語',
  },
  ja: {
    title: '1-1 の証明: 進み具合',
    sub: `README.md の進捗の木の項目を、README.md を変えたコミットごとに数えたもの。項目は証明するべき命題です。生成 ${GENERATED}`,
    share: '主定理が使う項目のうち、証明済み', shareOf: (d, u) => `${u} 項目のうち ${d}`,
    done: '証明済み ✅', open: 'まだ証明していない 🚨', unused: '主定理が使わない', names: '仮定の名前', tree: '木の全体',
    added: '木に足された項目', proved: '✅ になった項目',
    unusedOf: (d, o) => `✅ ${d} · 🚨 ${o}。ほかの数には入れない`,
    delta: (d, date) => `${date} から ${d}`,
    c1: '日ごとの木',
    c1sub: '各日の終わりの状態。下から、主定理が使う項目のうち証明済みのものと、まだのもの、その上に主定理が使わない項目。棒の高さが木の全体です。',
    c2: 'バーンダウン: まだ証明していないもの',
    c2sub: '主定理が使う 🚨 の項目の数（コミットごと）と、木の「(assumed: …)」に出てくる仮定の名前の数（その書き方が始まった 11/24 から）。',
    c3: '週ごとの項目',
    c3sub: '主定理が使う項目の、1 週間（月曜から日曜）の増減。2 本の棒が同じ高さなら、🚨 の数は変わりません。',
    c4: 'パートごと',
    c4sub: '各パートの今の項目。右の数は、主定理が使う項目のうち証明済みの割合です。',
    itemsOf: n => `${n} 項目`, commits: n => `コミット ${n} 件`, noCommit: 'コミットなし',
    partCount: (d, o, u) => `✅ ${d} · 🚨 ${o}` + (u ? ` · 使わない ${u}` : ''),
    parts: {
      '1-1-0': 'パート 0: ステージ全体',
      '1-1-a': 'パート a: フレーム 0 → 368、最初から縦の土管まで',
      '1-1-b': 'パート b: フレーム 368 → 459、縦の土管から地下の部屋まで',
      '1-1-c': 'パート c: フレーム 459 → 570、地下の部屋から横の土管まで',
      '1-1-d': 'パート d: フレーム 570 → 852、横の土管から地上で操作できるまで',
      '1-1-e': 'パート e: フレーム 852 → 1085、旗の近くまで走る',
      '1-1-f': 'パート f: フレーム 1085 → 1218、旗と城',
      '1-1-g': 'パート g: フレーム 1218 → 1748、城から 1-2 の始まりまで',
      '0-0': '複数のステージで共有するもの',
    },
    week: (a, b, part) => `${a}–${b}` + (part ? '（途中）' : ''),
    notes: '数え方: README.md の「## Progress」の節で、「- ✅」か「- 🚨」で始まる行を 1 項目とします（折りたたまれた行も数えます）。'
      + '項目が増えるのは、命題を細かく分けたときや、新しく必要な命題が見つかったときです。'
      + '「主定理が使わない」項目は、どのコミットでも同じ項目です（いちばん下の一覧。最後のコミットで決めたもの）。'
      + '「作業ツリー」の点は、このページを作った時点の、まだコミットしていない README.md です。',
    table: 'コミットごとの表',
    head: ['日時', 'コミット', '✅', '🚨', '使わない', '木の全体', '仮定の名前', 'メッセージ'],
    weekTable: '週ごとの表',
    weekHead: ['週', '木に足された項目', '✅ になった項目', '週の終わりの 🚨'],
    unusedSum: '除いた項目と、まだつないでいない項目',
    unusedRule: '「主定理が使わない」項目は、主定理 route_1_1 と hurry_1_1 の証明が使わない項目です。自分の定理ファイルを持つ ✅ 項目では、そのファイルの頂点の定理（同じファイルのほかの宣言が使わない定理）を、主定理が直接にもほかの定理を通しても使わないものです。'
      + '1-1-b-4 と 1-1-d-4 の下の項目は、route_1_1 がパート b と d を 1-1-b-3 と 1-1-d-3 から取るので、筋の外です。主定理が使わない項目の下の項目も、使わないものとします。'
      + '表の行に「まだつなぐものが残る」と書かれた ✅ 項目は「まだつないでいない」として、数に入れます。🚨 の項目は、筋の外のもの以外は数に入れます。この規則で決まらない項目も数に入れます。主定理が使わない項目には 4 種類あります。一覧に挙げた始まりの状態についての事実で一般の定理には要らないもの、後の項目に置き換えられた古い版、筋の外のより強い主張、まだ開いている項目へ向けた途中の一歩です。tools/unused_items.py が作成: ',
    unusedHead: ['項目', '', '種類', '理由'],
    kinds: { 'unused': '主定理が使わない（除く）', 'not joined yet': 'まだつないでいない（数に入れる）' },
    worktree: '作業ツリー', worktreeMsg: 'コミットする前の README.md',
    themes: { auto: '表示: 自動', light: '表示: 明るい', dark: '表示: 暗い' },
    other: 'English',
  },
};

let lang = 'en';
const T = () => TEXT[lang];
const css = name => getComputedStyle(document.documentElement).getPropertyValue(name).trim();
const pad = n => String(n).padStart(2, '0');
const md = d => `${d.getMonth() + 1}/${d.getDate()}`;
const fmtDate = s => { const d = new Date(s); return `${md(d)} ${pad(d.getHours())}:${pad(d.getMinutes())}`; };
const dayKey = s => { const d = new Date(s); return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`; };
const commitOf = p => p.commit == null ? T().worktree : p.commit;
const subjectOf = p => p.subject == null ? T().worktreeMsg : p.subject;
const signed = d => `${d > 0 ? '+' : d < 0 ? '−' : '±'}${Math.abs(d)}`;
const last = DATA[DATA.length - 1];

// the latest point at or before `days` days before the last point
function before(days) {
  const t = new Date(last.date).getTime() - days * 86400e3;
  let p = null;
  for (const q of DATA) if (new Date(q.date).getTime() <= t) p = q;
  return p;
}

// the state at the end of each calendar day, from the first point to the last; a day without a commit keeps the day before
function days() {
  const by = new Map(), n = new Map();
  for (const p of DATA) { const k = dayKey(p.date); by.set(k, p); n.set(k, (n.get(k) || 0) + 1); }
  const out = [];
  const d = new Date(DATA[0].date); d.setHours(12, 0, 0, 0);
  const end = new Date(last.date); end.setHours(12, 0, 0, 0);
  let cur = null;
  for (; d <= end; d.setDate(d.getDate() + 1)) {
    const k = dayKey(d);
    if (by.has(k)) cur = by.get(k);
    out.push({ day: k, p: cur, n: n.get(k) || 0 });
  }
  return out;
}

// the weeks, Monday to Sunday: the change of the used items from the end of the week before (the first week: from the first point)
function weeks() {
  const monday = s => { const d = new Date(s); d.setHours(0, 0, 0, 0); d.setDate(d.getDate() - (d.getDay() + 6) % 7); return d; };
  const by = new Map();
  for (const p of DATA) by.set(monday(p.date).getTime(), p);
  const out = [];
  let prev = DATA[0], cur = DATA[0];
  const end = monday(last.date).getTime();
  for (const d = monday(DATA[0].date); d.getTime() <= end; d.setDate(d.getDate() + 7)) {
    if (by.has(d.getTime())) cur = by.get(d.getTime());
    const sun = new Date(d); sun.setDate(sun.getDate() + 6);
    const part = NOW < new Date(sun.getFullYear(), sun.getMonth(), sun.getDate() + 1).getTime();
    out.push({ label: T().week(md(d), md(sun), part), added: cur.scopeN - prev.scopeN, proved: cur.doneN - prev.doneN, open: cur.openN });
    prev = cur;
  }
  return out;
}

function texts() {
  document.documentElement.lang = lang;
  document.title = 'smb-rta-lean 1-1: ' + (lang === 'ja' ? '進み具合' : 'progress');
  for (const el of document.querySelectorAll('[data-t]')) el.textContent = T()[el.dataset.t];
  document.getElementById('lang').textContent = T().other;
  document.getElementById('unusedbox').hidden = !UNUSED;
  if (UNUSED) document.querySelector('[data-t="unusedRule"]').textContent = T().unusedRule + UNUSED.generated + '.';
}

function el(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
}

function key(color, line) {
  const k = el('span', line ? 'key line' : 'key');
  k.style.background = `var(${color})`;
  return k;
}

// the figures now: the share proved, then the counts with their change in 14 days
function kpis() {
  const box = document.getElementById('kpis');
  box.innerHTML = '';
  const used = last.doneN + last.openN;
  const hero = el('div', 'tile hero');
  hero.append(el('div', 'label', T().share), el('div', 'value', `${Math.round(100 * last.doneN / used)}%`),
    el('div', 'detail', T().shareOf(last.doneN, used)));
  const meter = el('div', 'meter');
  const fill = el('span');
  fill.style.width = `${100 * last.doneN / used}%`;
  meter.append(fill);
  meter.setAttribute('role', 'img');
  meter.setAttribute('aria-label', `${T().share}: ${last.doneN} / ${used}`);
  hero.append(meter);
  box.append(hero);
  const p = before(14);
  // [field, label, color, whether a fall is good]
  for (const [k, color, fallGood] of [['openN', '--open', true], ['doneN', '--done', false], ['namesN', '--names', true]]) {
    const v = last[k];
    const t = el('div', 'tile');
    const label = el('div', 'label');
    label.append(key(color, k === 'namesN'), el('span', '', T()[k.slice(0, -1)]));
    t.append(label, el('div', 'value', v == null ? '—' : v));
    if (p && p[k] != null && v != null) {
      const d = v - p[k];
      t.append(el('div', 'detail' + ((fallGood ? d < 0 : d > 0) ? ' good' : ''), T().delta(signed(d), fmtDate(p.date))));
    }
    box.append(t);
  }
  const u = el('div', 'tile');
  const ul = el('div', 'label');
  ul.append(key('--unused'), el('span', '', T().unused));
  const ud = last.done - last.doneN, uo = last.open - last.openN;
  u.append(ul, el('div', 'value', last.unused), el('div', 'detail', T().unusedOf(ud, uo)));
  box.append(u);
}

function layout(height) {
  const ink2 = css('--ink2');
  const axis = {
    gridcolor: css('--grid'), linecolor: css('--axis'), zerolinecolor: css('--axis'),
    tickfont: { color: ink2, size: 12 },
  };
  return {
    height, margin: { l: 44, r: 24, t: 36, b: 40 },
    paper_bgcolor: css('--surface'), plot_bgcolor: css('--surface'),
    font: { family: 'system-ui, -apple-system, "Segoe UI", sans-serif', color: ink2 },
    hovermode: 'x unified',
    hoverlabel: { bgcolor: css('--surface'), bordercolor: css('--axis'), font: { color: css('--ink'), size: 12 } },
    legend: { orientation: 'h', x: 0, y: 1.02, yanchor: 'bottom', font: { color: ink2, size: 12 }, traceorder: 'normal' },
    xaxis: { ...axis },
    yaxis: { ...axis, rangemode: 'tozero', tickformat: ',d' },
  };
}

const config = { displaylogo: false, responsive: true, modeBarButtonsToRemove: ['lasso2d', 'select2d', 'autoScale2d'] };

// the tree day by day: stacked bars, the used proved items at the bottom
function treeChart() {
  const D = days();
  const x = D.map(r => r.day);
  const gap = { color: css('--surface'), width: 2 };
  const bar = (k, name, color) => ({
    type: 'bar', name, x, y: D.map(r => r.p[k]), marker: { color: css(color), line: gap },
    xperiod: 86400000, xperiodalignment: 'middle', hovertemplate: `${name}: %{y}<extra></extra>`,
  });
  const total = {
    type: 'scatter', mode: 'markers', name: T().tree, x, y: D.map(r => r.p.scope), showlegend: false,
    marker: { opacity: 0, size: 1 }, xperiod: 86400000, xperiodalignment: 'middle',
    customdata: D.map(r => r.n ? T().commits(r.n) : T().noCommit),
    hovertemplate: `${T().tree}: %{y} (%{customdata})<extra></extra>`,
  };
  const l = layout(380);
  l.barmode = 'stack';
  l.bargap = 0.3;
  l.barcornerradius = 3;
  l.xaxis = { ...l.xaxis, type: 'date', tickformat: '%m/%d', hoverformat: '%Y-%m-%d' };
  l.annotations = [{
    x: D[D.length - 1].day, y: last.scope, xref: 'x', yref: 'y', text: T().itemsOf(last.scope), showarrow: false,
    yanchor: 'bottom', yshift: 4, xanchor: 'right', font: { color: css('--ink'), size: 12 },
  }];
  Plotly.react('tree', [bar('doneN', T().done, '--done'), bar('openN', T().open, '--open'), bar('unused', T().unused, '--unused'), total], l, config);
}

// the open items, and the assumed names, at every commit
function downChart() {
  const line = (k, color, withCommit) => ({
    type: 'scatter', mode: 'lines', name: T()[k.slice(0, -1)], line: { color: css(color), width: 2, shape: 'hv' },
    x: DATA.map(p => p.date), y: DATA.map(p => p[k]), connectgaps: false,
    customdata: DATA.map(p => { const s = subjectOf(p); return [commitOf(p), s.length > 60 ? s.slice(0, 59) + '…' : s]; }),
    hovertemplate: `${T()[k.slice(0, -1)]}: %{y}` + (withCommit ? '<br>%{customdata[0]} %{customdata[1]}' : '') + '<extra></extra>',
  });
  const l = layout(320);
  l.margin.r = 56;
  l.xaxis = { ...l.xaxis, type: 'date', tickformat: '%m/%d', hoverformat: '%m/%d %H:%M', range: [DATA[0].date, last.date] };
  l.annotations = ['openN', 'namesN'].filter(k => last[k] != null).map(k => ({
    x: last.date, y: last[k], xref: 'x', yref: 'y', text: String(last[k]), showarrow: false, xanchor: 'left', xshift: 6,
    font: { color: css('--ink'), size: 12 },
  }));
  Plotly.react('down', [line('openN', '--open', true), line('namesN', '--names', false)], l, config);
}

// per week: the used items added to the tree, and the used items marked ✅
function weekChart() {
  const W = weeks();
  const box = document.getElementById('weeks');
  const unit = Math.max(200, (box.clientWidth || 500) - 68) / W.length;  // pixels per week
  const width = Math.min(0.36, 24 / unit), g = 1 / unit;                  // bars to 24 px, 2 px apart
  const bar = (k, name, color, offset) => ({
    type: 'bar', name, x: W.map(w => w.label), y: W.map(w => w[k]), width, offset,
    marker: { color: css(color) },
    text: W.map(w => String(w[k])), textposition: 'outside', cliponaxis: false,
    textfont: { color: css('--ink2'), size: 11 }, hovertemplate: `${name}: %{y}<extra></extra>`,
  });
  const l = layout(320);
  l.barmode = 'overlay';
  l.barcornerradius = 3;
  l.xaxis = { ...l.xaxis, type: 'category', tickfont: { color: css('--ink2'), size: 11 } };
  Plotly.react('weeks', [bar('added', T().added, '--added', -width - g), bar('proved', T().proved, '--done', g)], l, config);
}

// each part now: a thin bar of its items (proved, open, not used) and the share proved of the used ones
function partList() {
  const lg = document.getElementById('partsLegend');
  lg.innerHTML = '';
  for (const [k, color] of [['done', '--done'], ['open', '--open'], ['unused', '--unused']]) {
    const s = el('span');
    s.append(key(color), el('span', '', T()[k]));
    lg.append(s);
  }
  const box = document.getElementById('parts');
  box.innerHTML = '';
  for (const r of PARTS) {
    const used = r.done + r.open;
    const row = el('div', 'prow');
    const name = el('div', 'pname');
    name.append(el('span', '', r.key), el('span', 'pdesc', T().parts[r.key] || ''), el('span', 'pcount', T().partCount(r.done, r.open, r.unused)));
    const bar = el('div', 'pbar');
    const pct = used ? Math.round(100 * r.done / used) : 0;
    bar.tabIndex = 0;
    bar.setAttribute('role', 'img');
    bar.setAttribute('aria-label', `${r.key}: ${T().done} ${r.done}, ${T().open} ${r.open}, ${T().unused} ${r.unused}`);
    for (const [k, color] of [['done', '--done'], ['open', '--open'], ['unused', '--unused']]) {
      if (!r[k]) continue;
      const s = el('span');
      s.style.flex = `${r[k]} 1 0`;
      s.style.background = `var(${color})`;
      s.title = `${T()[k]}: ${r[k]}`;
      bar.append(s);
    }
    row.append(name, bar, el('div', 'pfig', `${pct}%`));
    box.append(row);
  }
}

function tableOf(id, head, rows, numeric) {
  const tbl = document.getElementById(id);
  tbl.innerHTML = '';
  const tr = (cells, tag) => {
    const r = document.createElement('tr');
    cells.forEach((c, i) => {
      const e = el(tag, numeric(i) ? 'n' : '', c);
      r.append(e);
    });
    tbl.append(r);
  };
  tr(head, 'th');
  for (const r of rows) tr(r, 'td');
}

function tables() {
  tableOf('table', T().head, [...DATA].reverse().map(p => [fmtDate(p.date), commitOf(p), p.doneN, p.openN, p.unused, p.scope,
    p.namesN == null ? '—' : p.namesN, subjectOf(p)]), i => i >= 2 && i <= 6);
  tableOf('weekTable', T().weekHead, weeks().reverse().map(w => [w.label, signed(w.added), signed(w.proved), w.open]), i => i >= 1);
}

// the items left out, and the items not joined yet
function why(w) {
  if (lang !== 'ja') return w;
  return w.replace(/^no top theorem of (\S+) is used; its row says that something is still to be joined$/, '$1 の頂点の定理を主定理が使わない。表の行に、まだつなぐものが残ると書かれている')
    .replace(/^no top theorem of (\S+) is used$/, '$1 の頂点の定理を主定理が使わない')
    .replace(/^under (\S+)$/, '$1 の下')
    .replace(/^off the route: exactly (\d+) frames; route_1_1 takes part (\w) from (\S+) \(at least \d+ counted frames\)$/, '筋の外: 「ちょうど $1 フレーム」。route_1_1 はパート $2 を $3（少なくとも $1 フレーム）から取る');
}
function unusedTable() {
  if (!UNUSED) return;
  tableOf('unused', T().unusedHead, UNUSED.items.map(r => [r.label, r.mark, T().kinds[r.kind] || r.kind, why(r.why)]), () => false);
}

function render() {
  texts();
  kpis();
  treeChart();
  downChart();
  weekChart();
  partList();
  tables();
  unusedTable();
  document.getElementById('theme').textContent = T().themes[theme];
}

// the language: #ja or #en in the address, else the last choice, else navigator.language
function pickLang() {
  const h = location.hash.slice(1);
  if (h in TEXT) return h;
  const s = localStorage.getItem('smb-burnup-lang');
  if (s in TEXT) return s;
  return (navigator.language || '').startsWith('ja') ? 'ja' : 'en';
}

// the page follows the system's light or dark mode; the button can fix one
const THEMES = ['auto', 'light', 'dark'];
let theme = localStorage.getItem('smb-burnup-theme') || 'auto';
function applyTheme() {
  if (theme === 'auto') document.documentElement.removeAttribute('data-theme');
  else document.documentElement.setAttribute('data-theme', theme);
}

document.getElementById('theme').addEventListener('click', () => {
  theme = THEMES[(THEMES.indexOf(theme) + 1) % THEMES.length];
  localStorage.setItem('smb-burnup-theme', theme);
  applyTheme();
  render();
});
document.getElementById('lang').addEventListener('click', () => {
  lang = lang === 'ja' ? 'en' : 'ja';
  localStorage.setItem('smb-burnup-lang', lang);
  history.replaceState(null, '', '#' + lang);
  render();
});
window.addEventListener('hashchange', () => { lang = pickLang(); render(); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', render);
let resizeTimer = null;
window.addEventListener('resize', () => { clearTimeout(resizeTimer); resizeTimer = setTimeout(weekChart, 150); });

lang = pickLang();
applyTheme();
render();
</script>
</body>
</html>
'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=os.path.join(REPO, 'docs', 'burnup.html'))
    a = ap.parse_args()
    un = unused()
    gone = frozenset(r['label'] for r in un['items'] if r['kind'] == 'unused') if un else frozenset()
    pts, prt = points(gone)
    js = lambda v: json.dumps(v, ensure_ascii=False).replace('</', '<\\/')
    now = datetime.datetime.now().astimezone()
    page = PAGE.replace('__GENERATED__', now.strftime('%Y-%m-%d %H:%M %z')).replace('__NOW__', str(int(now.timestamp() * 1000)))
    page = page.replace('__UNUSED__', js(un)).replace('__PARTS__', js(prt)).replace('__DATA__', js(pts))
    with open(a.out, 'w', encoding='utf-8') as f:
        f.write(page)
    p = pts[-1]
    print(f'{a.out}: {len(pts)} points; last {p["date"]} scope {p["scope"]} done {p["done"]} '
          f'open {p["open"]} names {p["names"]}; without the {len(gone)} unused items: '
          f'scope {p["scopeN"]} done {p["doneN"]} open {p["openN"]} names {p["namesN"]}; '
          f'{len(prt)} parts')


if __name__ == '__main__':
    main()
