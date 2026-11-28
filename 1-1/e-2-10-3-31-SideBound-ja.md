[← Back](README-ja.md) | [English](e-2-10-3-31-SideBound.md) | [Japanese](e-2-10-3-31-SideBound-ja.md)

# 横のタイマーは押し戻しの値より大きくならず、その値で終わるフレームは速さ 0 で終わる

フィールド `Moves.stop` の場合 B（[補正が止めるフレームは画面の左端で終わる](e-2-10-3-23-StopClamp-ja.md)）は、横の当たりのタイマーが押し戻しの値で終わったフレームのあと、画面の左端より左で始まるフレームでした。第 41 ラウンドは、パート e の走りのどのフレームでもタイマーの主な制御が 0 であることを証明しました（[操作中のどのフレームでもタイマーの主な制御は 0 のまま](e-2-10-3-30-TimerZero-ja.md)）。ここでは 1 つのフレームの 3 つの歩きで、フレームをまたいで横のタイマーを押さえ、押し戻しの値で終わるフレームは速さ 0 で終わることを示します。速さ 0 からは、1 つのフレームはスクロールの処理までにマリオを高々 1 px 動かします。だから場合 B は定理になり、フィールド `Moves.stop` はそれを求めなくなります。

**主張（第 42 ラウンド）.** 次のように書きます。

```
s(m)   = m での横の当たりのタイマー            t = 押し戻しの値（PushTimer.pushT、16、押し戻しのコードから読む）
v(m)   = m での速さ                            tc(m) = m でのタイマーの主な制御
n₀     = プレイヤーの処理に初めて来るところ。Q = スクロールの処理の呼び出し（PlayerSubs）
```

1. `SideBound.frame_side`: `m` からの操作中のフレームがプレイヤーの処理に来て、`PushTimer.pix_end` の仮定を満たすとします（操作中の待ちのループで始まり、どの命令も `FrameKeep.guardE` の `CleanK` を満たし、処理、モード、タスクをアドレスで書かず、エリアの値。Q からはどの命令も `PositionKeep.PosW` を満たし、タイマーに届きうる書き込みでは `PushTimer.SideW` を満たす）。そのとき

```
tc(m) = 0 ∧ s(m) ≤ t  →  s(frame m i) ≤ t  ∧  (s(frame m i) = t → v(frame m i) = 0)
```

2. `SideBound.side_subs`: そのようなフレームで s(Q) < t。
3. `SideBound.v0_step`: `hstep` の範囲にある速さ 0 の状態 `s` と、どの入力 `i` でも

```
sbyte (hstep s i).v ≤ 16        （だから Q までの動きは高々 16·16 = 256、つまり 1 px）
```

4. `SurfaceFrames.OnFrames` のフレームで（`seq j` は数えるフレーム `j` の終わり）:

```
OnFrames.frameSide : tc(fm j) = 0 ∧ s(fm j) ≤ t  →  s(seq j) ≤ t ∧ (s(seq j) = t → v(seq j) = 0)     （1 ≤ j < g）
OnFrames.sideAll   : ∀ j < g,  s(seq j) ≤ t
OnFrames.sideStop  : 1 ≤ j < g ∧ s(seq j) = t  →  v(seq j) = 0
OnFrames.stopB     : 1 ≤ j < g、Clean(a)、Far(a)、a = seq (j − 1)、
                     pixel16(a) < left16(a) ∧ s(a) = t  →  ∀ k ≥ arrAt, pc(trace k) = PlayerSubs → P(trace k) ≤ P(a) + 256
```

`OnFrames.stopAt` は、フィールドの場合 B のかわりに `stopB` を使います。新しいフィールドは

```
Moves.stop : ∀ k ≥ n₀, pc(trace k) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
             left16(Q) < pixel16(Q) → s(b) = t → P(Q) ≤ P(a) + 256          （Q = trace k、b = フレームの終わり）
```

前より求めることは少なくなります: 場合 A、つまりスクロールの処理で画面の左端より右にいて、横のタイマーが押し戻しの値で終わるフレームだけです。

操作を得たとき: `Start` に新しい部分 `sideS`、s(m) = s(B.m) があり、`start_of_state` が横の土管の変化の行からそれを証明します（`rowStart` は操作のある行のどの状態にもそれを求めます）。`numbersCheck` は s(B.m) ≤ t と tc(B.m) = 0 を求め、`AreaRun` はそれを `side₀` と `tc₀` として持ちます。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません: タイマーの位置はスクロールの処理がそれをロードする命令のオペランド、押し戻しの値は押し戻しのコードから読みます。

**証明.** TaintRun の抽象機械の 3 つの歩き（フレームの部分ごとに 1 つ）と、`Potential` のポテンシャルです。

* 歩き 1: フレームの始めから、プレイヤーの処理に初めて来るところまで。1 ≤ s(m) < t では、第 29 ラウンドの歩きが s(n₀) = s(m) か s(m) − 1 を与えます（`SideTimer.side_at`）。だから s(n₀) < t です。s(m) = 0 と s(m) = t では、タイマーの主な制御を追う `CtrlKeep` の歩きを、両方のバイトが知られた状態から始めます: tc が 0、s が 0 か t（`startS`、`ksOf`）。両方が知られていれば、タイマーの処理は 1 つの分かれだけをとります: 0 は飛ばし、t は減らします。切れ目で歩きは、s が 0 か t − 1 と知られていることを求めます（`cfgS`、`side_cutS`）。表の状態は、一時停止のバイトの値がちがえば合わせません（`SideTimer.sideTable` と同じ）。合わせると確かめは false でした: 一時停止の道は t のまま、ほかの道は t − 1 で、一時停止の飛ばしのあと両方が同じ場所に来て、探索がそれを合わせたからです。
* 歩き 2: プレイヤーの処理からスクロールの処理の呼び出しまで。`PlaceKeep.keep_place` が s を保ちます（第 28 ラウンド）。
* 歩き 3: スクロールの処理の呼び出しからフレームの終わりまで。`PushTimer` の歩き（`PushTimer.walkKS`。その守り `guardS` は s と速さを守る）で、Q から s を追います（`sbCfg`、`side_end`）。s をアドレスで書く書き込み（押し戻しのもの）の直前で、s を追うのをやめます。フレームの終わりでは、s がまだ追われているか、s が t、速さが 0 と知られていることを求めます（`finSB`）: 押し戻しは同じ道で s に t を、速さに 0 を書き、歩きは、そのあとのどの道でも速さがフレームの終わりまで 0 と知られたままであることを示します。だからフレームは s(Q) < t で終わるか、s = t、v = 0 で終わります。
* 数えないフレームは s を保ち（`OnFrames.nearLag`、第 29 ラウンド）、どのフレームも tc = 0 で始まります（`OnFrames.tcStart`、第 41 ラウンド）。操作を得たときからの帰納法で、どの数えるフレームも s ≤ t で終わります（`OnFrames.sideAll`）。
* 場合 B（`OnFrames.stopB`）: フレームは左端より左で始まるので、最初のフレームではありません（`OnFrames.notLeft0`、操作を得たときの端）。前のフレームは数えるフレームで、s = t で終わるので v = 0 で終わります（`OnFrames.sideStop`）。速さ 0 からは押す側は覆われず（`masked_clean`）、Q までの動きは `hstep` にしたがい、マリオを 16·v(Q) 動かします（`Moves.moveQ`: `Moves.toAt` と `at_subs` のうち、フレームの残りがいらない部分）。`v0_step` で v(Q) ≤ 16 です。`Potential` のポテンシャル Φ = |V| + w は 1 つのフレームで高々 g_fast 増え（`Potential.Facts`）、速さ 0 の状態の Φ はその副速度に高々 2·c を足したもので、256·v ≤ |V| ≤ Φ です。ROM の確かめ `v0Check` は 255 + 2·c + g_fast < 17·256 です。

`TimerZero` とこのファイルの確かめは、いまは `numbersCheck` の部分です（`Numbers.tzC`、`Numbers.sbC`、`AreaRun.tz`、`AreaRun.sb`）。だから第 41 ラウンドの私的なファイル `Proof/TimerZero.lean` はなくなりました。第 41 ラウンドのフレームでの定理は、`OnFrames.stopAt` が使うので、`Theorems/TimerZero.lean` から `Theorems/SurfaceFrames.lean` へ移りました。`Theorems/TimerZero.lean` には歩きが残ります。

**測ったこと.**

| 確かめ | 何を | 結果 |
|---|---|---|
| ネイティブの試し（下書き） | 横の土管の変化の行: 操作のある状態は s を `B.m` の値で知る | 2,280 の状態、操作のあるもの 4、4 つとも 0 として知る |
| ネイティブの試し（下書き） | s = 0 からの歩き 1: 探索、確かめ | 10,482 の状態、失敗 0。true（1.2 秒） |
| ネイティブの試し（下書き） | s = t からの歩き 1、表の鍵に一時停止のバイトがないとき | false（一時停止の道がほかの道と合わさった） |
| ネイティブの試し（下書き） | s = t からの歩き 1、表の鍵に一時停止のバイトがあるとき | 10,484 の状態、失敗 0。true（1.1 秒） |
| ネイティブの試し（下書き） | 歩き 3: 探索、確かめ | 20,499 の状態、失敗 0。true（2.6 秒） |
| ネイティブの試し（下書き） | `v0Check` | true |
| 私的な証明 `Proof.PoleJoin`（`prove.py`） | `native_decide` での、`TimerZero.check` と `SideBound.check` を含む `numbersCheck` | true。`prove.py` EXIT 0。`Proof.PoleJoin` は負荷のある機械で 269 秒で作れる（第 39 ラウンド: 184 秒から 224 秒） |
| `surface-frames-check FM2 200` | どのフレームでも `Moves`（新しい `stop`、`stopCaseBB` としての昔の場合 B、`sideEndB` としての横のタイマーの上限）と、昔の場合 B のフレーム | 239,510 のフレーム。8 つの組のどれでも `Moves` の失敗 0。昔の場合 B のフレーム 0 |
| `route-check`、`edge-real`、`collide-real`、`pos-after-real`、`pos-keep-real`、`keep-frames-check`、`phase-frames-check`、`up-clean-u` | 第 41 ラウンドと同じ | exit 0、第 41 ラウンドと同じ出力 |

測ったどのフレームも、横のタイマーが押し戻しの値で終わったフレームのあと画面の左端より左で始まりませんでした。だから昔の場合 B は実際の走りでは見られませんでした。それでも、いまは定理です。

**ここで証明していないこと.**

- `Moves.stop` の場合 A: スクロールの処理で画面の左端より右にいて、スクロールの処理の位置で速さ 0 で終わり、横のタイマーが押し戻しの値で終わるフレーム。そのようなフレームはこのフレームで押し戻しました。フィールドは、そこでの位置がフレームの始めから高々 1 px 先であることを求めます。
- `clampR`（フレームをまたいでスクロールのロックが 0）: このラウンドでは変わりません。`TimerZero` の歩き 3 で、タイマーの主な制御のかわりにスクロールのロックを追う試し（スクロールの処理の呼び出しで 0 と知られ、探索が保つ）: 299,810 の状態で失敗はないが、表の状態のうち 298,690 はロックを 0 と知らない。スクロールの処理のあと、操作中のフレームでアドレスでそれを置きうる書き込みは 2 つ: 画面の下への落下（`PlayerHole`。縦のページだけを調べ、そのフレームでは処理のバイトを書かない）と、スクロールのロックのエリアのオブジェクト（エリアのデータの、`AreaInv.Inv` が上を押さえない偶数の位置）。証明には、フレームをまたいだ縦のページの上限と、第 38 ラウンドの読み込みの位置の上限がいります。

第 43 ラウンド（[押し戻しをそのフレームで打ち消せるのは、補正か 2 度目の押し戻しだけ](e-2-10-3-32-PushCancel-ja.md)）: `Moves.stop` の場合 A は、スクロールの処理のあとで補正を走らせるか、マリオを動かした押し戻しの呼び出しのあとでもう一度押し戻しを走らせるフレームでだけ求めます。

第 43 ラウンド（測っただけ、スクラッチの評価）: スクロールの固定について同じ歩きを、固定のバイトとマリオの縦のページも歩きのガードで守り、探索が失ったバイトを記録するようにして（`SideAcross.searchI` の一覧に両方を入れて）走らせました: 299,809 個の状態、失敗なし。固定が失われるのはちょうど 2 つの命令です: 画面の下への落下の書き込み（縦のページが 2 以上かだけを調べる）と、旗竿との当たり（タッチ）。縦のページは、物体のコードの `X` を通る 3 つの書き込みで失われます。探索が保存する状態は固定を保たず（298,689 個が知らない）、これが第 42 ラウンドの数です。失ったバイトの記録が、本当に失われる場所を示します。だから証明には、スクロールの処理のあとのどの命令でも両方のバイトを守ること（1 つの命令の条件か、もっと大きい `FrameKeep.guardE`）、フレームをまたいで縦のページが 2 より小さいこと、タッチのフレームを別にすることが要ります。

**ファイル:** 新しい `Theorems/SideBound.lean`。`Theorems/SurfaceFrames.lean`（`sideBytes`、`Start.sideS`、`rowStart`、`start_of_state`、`numbersCheck` の 5 つの部分、`Numbers`、`AreaRun`、`Moves.moveQ`、ここへ移した第 41 ラウンドの節、`OnFrames.frameSide`、`sideAll`、`sideStop`、`notLeft0`、`stopB`、`sideWAll`。`castleRowAt` は使わない仮定を 1 つ失った。`stopAt`、`movesAt`、`one_of_frames`、`vert_of` は `Potential.Facts` をとる。フィールド `Moves.stop`。走査の `stopB`、`stopCaseBB`、`sideEndB`、`MovesScan.caseB`）。`Theorems/TimerZero.lean`（import とフレームの節）。`Main.lean`（`Proof/TimerZero.lean` を作る処理をなくした。`surface-frames-check` の数え 1 つ）。
