[← Back](README-ja.md) | [English](e-2-10-3-32-PushCancel.md) | [Japanese](e-2-10-3-32-PushCancel-ja.md)

# 押し戻しをそのフレームで打ち消せるのは、補正か 2 度目の押し戻しだけ

フィールド `Moves.stop` の場合 A（[横のタイマーは押し戻しの値より大きくならず、その値で終わるフレームは速さ 0 で終わる](e-2-10-3-31-SideBound-ja.md)）は、スクロールの処理の呼び出し `Q` で右に動き、そこで画面の左端より右にいて、速さ 0 で、`Q` の位置で、横の当たりのタイマーが押し戻しの値で終わる（このフレームで押し戻しがあった）フレームについてのものです。`Q` のあとで位置を書くのは、画面の端での補正と押し戻しだけです（フィールド `posW`）。1 回の押し戻しはマリオを 1 px 動かすか、動かしません。だから `Q` の位置でフレームが終わるには、押し戻しと、同じフレームでそれを打ち消すものが要ります。ここではそのことを証明します。そのようなフレームは `Q` のあとで補正を走らせるか、マリオを動かした押し戻しの呼び出しのあとでもう一度押し戻しを走らせます。フィールド `Moves.stop` は、そのようなフレームでだけ求めるようになります。

**主張（第 43 ラウンド）.** 次のように書きます。

```
Q = trace k    スクロールの処理の呼び出し（PlayerSubs）。プレイヤーの処理に来てから最初のもの。b = フレームの終わり
s(m)           m での横の当たりのタイマー。t = 押し戻しの値（PushTimer.pushT、16、押し戻しのコードから読む）
P(m)           マリオの位置（ページ、ピクセル、端数）
pushes(n)      入口 n での押し戻し自身の判定（横のバイトと速さの ImpedePosition.pushes）。この呼び出しがマリオを動かすとき true

Undo(k) :=  (∃ n ≥ k、フレームの中、pc(n) = 補正の入口)
          ∨ (∃ n₁ < n₂、k ≤ n₁、n₂ はフレームの中、pc(n₁) = pc(n₂) = 押し戻しの入口 ∧ pushes(n₁))
```

1. `PushCancel.cancel_frame`: 操作中の `m` からの 1 つのフレームを、`SideBound.frame_side` の仮定で考えます（待ちのループで操作中に始まる、どの命令でも `FrameKeep.guardE` の `CleanK`、ルーチン・モード・タスクへのアドレスでの書き込みがない、エリアの値、始まりでタイマーの主な制御が 0 で s ≤ t、`Q` からはどの命令も `PositionKeep.PosW` を満たし、タイマーに届きうる書き込みでは `PushTimer.SideW` を満たす）。このとき

```
P(b) = P(Q)  ∧  s(b) = t   →   Undo(k)
```

2. `PushCancel.cancel_end`（`Q` からの部分の鎖）: `Q` のあとで補正が走らず、マリオを動かした押し戻しの呼び出しのあとで押し戻しが走らず、P(b) = P(Q) で、押し戻しと補正の外の命令が s(Q) で始まれば s(Q) で終わるなら、s(b) = s(Q)。
3. `PushCancel.keep_x`（`Q` からの 1 つのフレームの歩き）: `Q` からのフレームの命令で、押し戻しと補正の外にあって s(Q) で始まるものは、s(Q) で終わる。
4. `ImpedePosition.routine_returnT`: `ImpedePosition.routine_return` に 1 つ加えたもの。マリオを動かさない押し戻しの呼び出し（`pushes` が false）は、入口の横のタイマーのまま戻る。
5. `SurfaceFrames.OnFrames.cancelAt`: タッチより前のどの数えるフレームでも `cancel_frame`（始まりでタイマーの主な制御が 0 なのは `OnFrames.tcStart`、s ≤ t は `OnFrames.sideAll` と `OnFrames.nearLag` から）。

フィールド `Moves.stop` は狭まります。前（第 42 ラウンド）:

```
stop : ∀ k ≥ n₀, pc(Q) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
         left16(Q) < pixel16(Q) → s(b) = t → P(Q) ≤ P(a) + 256
```

今:

```
stop : ∀ k ≥ n₀, pc(Q) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
         left16(Q) < pixel16(Q) → s(b) = t → Undo(k) → P(Q) ≤ P(a) + 256
```

前より求めることが少なくなりました。`Q` のあとで補正を走らせるフレームか、マリオを動かした押し戻しのあとでもう一度押し戻しを走らせるフレームだけです。`OnFrames.stopAt` は `Undo(k)` を `OnFrames.cancelAt` から得ます。`cancel_frame` は、前提の 0 < v(Q)、v(b) = 0、left16(Q) < pixel16(Q) を使いません。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません。タイマーの番地は押し戻しがそれに書き込む命令のオペランドで、チェックはそれがスクロールの処理の読む番地と同じことを確かめます。

**証明.**

* 部分の鎖（`PositionKeep.keep_end` と同じ）。`Q` からフレームを、2 つの呼び出しの外の命令ごとと、押し戻しや補正の入口ごとに切ります。`PositionWriters.writers_end` が `FrameW` を与えます。押し戻しの入口で機械は `Good` で、呼び出しは 2 つの呼び出しの外へ戻り、呼び出しの中への一歩は中からか入口からです。仮定により補正は走りません。鎖にそって:
  * 2 つの呼び出しの外の命令は位置のバイトを書かず（`ord_of`、`PosW` から）、s(Q) で始まれば s を保ちます（`keep_x`）。
  * マリオを動かさない押し戻しの呼び出しは、位置と s を保ちます（`ImpedePosition.routine_returnT`）。
  * マリオを動かす呼び出しは、2²⁴ を法として 256·δ（δ = ±1）だけ動かします。そのあと押し戻しは走らず（仮定）、補正も走らないので、あとの命令はどれも 2 つの呼び出しの外にあり、位置を保ちます（`rest_keep`）。すると P(b) ≡ P(Q) + 256·δ となり、P(b) = P(Q) に反します。
  だからマリオを動かす呼び出しはなく、フレームは s(Q) で終わります。しかし s(Q) < t（`SideBound.side_subs`）で、s(b) = t です。
* 歩き（`keep_x`、チェック `checkX`）。TaintRun の抽象機械で、`Q` からフレームの終わりまで、`SideBound` の歩き 3 の表（s を追う、TaintRun のカウンタ）の上を歩きます。条件を 2 つ足します:
  * どの状態でも: s を追っているか、t と知っている（`okJ`）。
  * どの一歩でも: 押し戻しと補正の外の命令で s を追っている状態からは、s を追う状態へ進む（`xOK`）。
  機械の上で（`live_stepKX`、`coverKX`）: `Q` からのフレームのどの命令も、歩きの状態に覆われます。s = s(Q) の命令では、t ≠ s(Q) なので状態は s を追っています。2 つの呼び出しの外では次の状態も s を追うので、次の命令も s(Q) です。
* 押し戻しのまとめ。`ImpedePosition` のチェックは、マリオを動かさない押し戻しの道でもタイマーを保つことを確かめるようになりました（`prefixW`、`tailCheck`）。だから `run_bytesT`、`routineT`、`routine_returnT` がそれを言います。前の定理は系で、主張は同じです。

**測ったこと.**

| チェック | 内容 | 結果 |
|---|---|---|
| ネイティブのテスト（スクラッチ） | 歩き 3 の探索で、押し戻しの入口にある状態 | 8 個。そのうち 3 個はマリオを動かした呼び出しのあと（タイマーを 16 と知り、速さ 0）で、どれも足場との横の当たりの戻り番地 |
| ネイティブのテスト（スクラッチ） | `checkX`（歩き、その表、フレームの始まりからの鎖） | true、2.9 秒。表は 8,079 個の状態で、失敗 0 |
| ネイティブのテスト（スクラッチ） | タイマーを見張る `ImpedePosition.check`、`PositionKeep.pCheck` | true（0.8 秒）、true（5.3 秒） |
| ROM（スクラッチ） | `FrameKeep.storesTo` が横のタイマーへのアドレスでの書き込みを見つける場所 | 2 つ: 押し戻しの `STY` と、別の命令のオペランドから始まる一致。だから ROM 全体を調べるやり方は使えず、歩きは着いた命令だけを確かめる |
| 非公開の証明 `Proof.PoleJoin`（`prove.py`） | `PushCancel.checkX` を入れた `numbersCheck`、タイマーを見張る `impede_position_check` | true。`prove.py` EXIT 0（混んだ機械で 29 分）。`Proof.PoleJoin` は 308 秒（第 42 ラウンド: 269 秒。ほかの非公開の証明も 1 割ほど遅い） |
| `surface-frames-check FM2 200` | どのフレームでも `Moves`: 狭めたフィールド（`stop`）、第 42 ラウンドのフィールド（`stop of round 42`）、このファイルの定理（`cancel (a theorem)`）。場合 A のフレームと、`Undo` の 2 つの部分のフレーム | 8 組、239,510 フレーム。どの組でも `Moves` の失敗 0。場合 A の前提をもつフレーム: どの組でも 0。スクロールの処理のあとで補正が走るフレーム: 4,509（0、0、2,207、16、253、414、1,619、0）。マリオを動かした呼び出しのあとで押し戻しがまた走るフレーム: 0。だから狭めたフィールドが求める測ったフレームは 0 |
| `edge-real FM2 256` | 5 組で同じ条件 | 第 42 ラウンドと同じ出力: `movesScan` が失敗するのは、きれいに始まらないフレームでの古い保存した速さと `after` だけ。1 つのフレームで押し戻しの呼び出しは高々 1 回。フレームの始まりでの画面の上の位置は高々 120 px |
| `route-check`（3 つの走り）、`keep-frames-check`、`phase-frames-check`、`up-clean-u`、`pos-keep-real`、`collide-real`、`pos-after-real` | 第 42 ラウンドと同じ | exit 0、第 42 ラウンドと同じ出力（時間を除く） |

**ここで証明していないこと.** `Undo` のあるフレームでの `Moves.stop`。抽象的な歩きでは、マリオを動かした押し戻しのあとの 2 度目の押し戻しの呼び出しは、足場との横の当たりからしか来ません。また、右端での補正は、マリオが右端の 15 px 左にいて右を押しているとき、+1 px の押し戻しを打ち消せます。補正がマリオを 1 px 左へ動かして止め、そのあと押し戻しが 1 px 右へ動かします。スクロールの処理で左端より右にいるとき、補正が走るのは、マリオが画面の右の 16 px にいるか、左端より 255 px より右にいるときだけです（第 32 ラウンドの補正の選び方の評価）。フィールドをなくすには、パート e の走りで足場との横の当たりが走らないことと、スクロールの処理でマリオが画面の右の 16 px にもその先にもいないことを示します。`clampR` は変わりません。

**第 44 ラウンド.** フィールドのために `Undo` の 2 つの部分を狭めます。補正の部分は、スクロールの処理でマリオが画面の右の 16 px にいるフレームに（[1-1-e-2-10-3-33](e-2-10-3-33-ClampPlace-ja.md)）、2 度目の押し戻しの部分は、足場との横の当たりからの押し戻しに（[1-1-e-2-10-3-34](e-2-10-3-34-PushPlatform-ja.md)）。そのために `cancel_end` が求めることを減らしました: マリオを動かした呼び出しの戻りより後、タイマーが押し戻しの値の命令からの押し戻しの入口がないこと（`hnp`）。`cancel_frame` の主張は同じです。

**ファイル:** 新しい `Theorems/PushCancel.lean`。`Theorems/ImpedePosition.lean`（`Sites.timer`、`prefixW`、`prefixCheck` と `tailCheck` の見張りのリスト、`run_bytesT`、`routineT`、`routine_returnT`）。`Theorems/SurfaceFrames.lean`（フィールド `Moves.stop`、`OnFrames.cancelAt`、`OnFrames.stopAt`、`PushCancel.checkX` を入れた `numbersCheck`、`Numbers.pxC`、`AreaRun.px`。走査: `Undo` を入れた `stopB`、`cancelB`、`caseAB`、`MovesScan.caseA`、`undo`、`clampAfter`、`pushAgain`）。`Main.lean`: `surface-frames-check` の 4 つの数。
