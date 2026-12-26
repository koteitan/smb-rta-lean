[← Back](README-ja.md) | [English](e-2-10-3-33-ClampPlace.md) | [Japanese](e-2-10-3-33-ClampPlace-ja.md)

# 左端より右では、スクロールの処理のあとの補正は画面の右の 16 px でだけ走る

第 43 ラウンド（[押し戻しをそのフレームで打ち消せるのは、補正か 2 度目の押し戻しだけ](e-2-10-3-32-PushCancel-ja.md)）は、フィールド `Moves.stop` を、スクロールの処理の呼び出し `Q` のあとで画面の端での補正を走らせるフレームか、マリオを動かした押し戻しのあとでもう一度押し戻しを走らせるフレームでだけ求めます。ここでは 1 つ目の場合を `Q` での条件に狭めます。操作中のフレームで、`Q` でマリオが画面の左端より右にいて、`Q` のあとで補正が走るなら、`Q` でマリオは画面の右の 16 px にいるか、その先にいます。同じ定理でフィールド `clampR` も狭めます。

**主張（第 44 ラウンド）.** 次のように書きます。

```
Q = trace k      スクロールの処理の呼び出し（PlayerSubs）。プレイヤーの処理に来てからただ 1 つのもの
left16(m)        画面の左端（ページとピクセル）。pixel16(m) = マリオのページとピクセル
amt₁             右の補正の量（ClampSide.amt … 1、ROM から読む: 16）
Clamp(k)  :=  ∃ n ≥ k、フレームの中、pc(n) = 補正の入口
```

1. `ClampPlace.far_frame`: 操作中の `m` からの 1 つのフレームを、`PositionWriters.writers_end` の仮定と各命令の時間の仮定で考えます。`k` はプレイヤーの処理に来てからただ 1 つのスクロールの処理の呼び出しです。`k` で機械は `Good` で、右端は左端の 255 px 右にあり（`RightEdge.Rel`）、`EdgeStep.NearX` が成り立ち、スクロールへの足場の力は 0 です。`k` からはフレームのどの命令も `EdgeStep.keep_r` の切れ目ではありません（フィールド `posW` から）。このとき

```
left16(Q) < pixel16(Q)  ∧  Clamp(k)   →   left16(Q) + 256 ≤ pixel16(Q) + amt₁
```

2. `ClampPlace.stack_q`: スクロールの処理の呼び出しで、スタックはプレイヤーの処理のもの（`FrameModel.ctrlStack`）。
3. `ClampPlace.far_of_sel`: 右端が左端の 255 px 右にあり（2¹⁶ を法として）、マリオが左端より右にいるとき、画面外のビットのルーチンが補正を選ぶなら、マリオは左端から `256 − amt₁` px 以上右にいる。
4. `SurfaceFrames.OnFrames.clampFarAt`: タッチより前のどの数えるフレームでも `far_frame`（`k` がただ 1 つ: `GuardE.subs_onceE`。`Q` での `Good` と端: `EdgeStep.keep_r`、`EdgeStep.keep_q`。255 px: `OnFrames.relAll`、`OnFrames.edgeLag`。`NearX`: `OnFrames.nearAt`。足場の力 0: `OnFrames.platQ`）。

2 つのフィールドが狭まります。

`Moves.stop`、前（第 43 ラウンド）:

```
stop : ∀ k ≥ n₀, pc(Q) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
         left16(Q) < pixel16(Q) → s(b) = t → Undo(k) → P(Q) ≤ P(a) + 256
```

今:

```
stop : … → s(b) = t → UndoP(k) → P(Q) ≤ P(a) + 256
UndoP(k) := (Clamp(k) ∧ left16(Q) + 256 ≤ pixel16(Q) + amt₁) ∨ （PushPlatform.UndoQ の 2 つ目の場合）
```

2 つ目の場合は [マリオを動かした押し戻しのあと、押し戻しがもう一度走るのは足場との横の当たりからだけ](e-2-10-3-34-PushPlatform-ja.md) のものです。`OnFrames.stopAt` は `UndoP(k)` を `OnFrames.cancelAtP` と `OnFrames.clampFarAt` から得ます（`ClampPlace.undoP_of`）。

`clampR`、前（第 23 ラウンド）:

```
clampR : ∀ j, 1 ≤ j < g → ∀ k n, arr ≤ k ≤ n → pc(Q) = PlayerSubs → 0 < v(Q) → v(seq j) = v(Q) →
           frame(n) = そのフレーム → ClampR(trace n)
```

今は結論の前に前提が 1 つ増えます:

```
           … → (left16(Q) < pixel16(Q) → left16(Q) + 256 ≤ pixel16(Q) + amt₁) → ClampR(trace n)
```

ほかのフレームでは `Q` のあとで補正が走らない（`OnFrames.clampFarAt`）ので、補正の入口での `ClampR` は示すことがなく成り立ちます。`OnFrames.keepAt` はこれで場合を分けます。どちらのフィールドも前より求めることが少なくなりました。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません。量は補正のコードから読み、チェック `selCheck` は 65,536 通りの差をすべて調べます。

**証明.**

* 画面外のビットのルーチン（`ClampSide.chk_run`）とその前のスクロールの部分（`RightEdge.scroll_relA`）は、知っているコードの区間です。第 44 ラウンドでは、どの区間も補正の入口でも止まるようにしました。そこではゴールが入口でなければゴールは失敗します（`ClampSide.InFrameA`、`stopA` を使う `pieceSY` と `pieceYA`）。だから成功した区間は、終わりより前に補正の入口に来ません。`Q` からフレームが補正の入口に初めて来るのはルーチンの終わりで、ルーチンの選び方 `ClampSide.selM` が補正のときだけです。
* 選び方が補正でないとき、ルーチンはスクロールの処理の戻る命令で終わり、それは補正の入口ではありません（`selCheck`）。その 1 歩あとでスタックは `Q` のもので、それはプレイヤーの処理のスタックです（`stack_q`: `AfterKeep` の最初の部分の歩きで、終わりでスタックを求める `atS`）。そこではスクロールの処理の呼び出しは閉じています（`PositionWriters.Ph0` が偽）。一方、あとの補正の入口では開いていて（`PositionWriters.AtW.phC`）、戻りのあとの機械までさかのぼってずっと開いています（`PositionOrder.ph_down`）。これは矛盾です。だから `Q` のあとで補正の入口は来ません。
* 選び方が補正のとき: ルーチンの始め `Q₂` での左端は、`Q` のものか、スクロールが許されて `Y ≤ X` だけ右へ動いたものです（`ScrollRule.scroll_call`）。補正の戻りもスクロールの処理の戻りも呼び出しの次の命令に来て、そこでの端はフレームの終わりのものです（`EdgeStep.keep_r`）。だから 2 つの端は同じです。`NearX` により、スクロールは端をマリオの先へ動かさないので、`Q₂` でもマリオは端より右にいます。`far_of_sel` が `Q₂` での、したがって `Q` での限りを与えます（マリオのピクセルは同じ）。
* `selCheck`（ROM の上で）: 右端とマリオのピクセルの差 `d` のどれでも、ルーチンは補正を選ばないか、`d < amt₁` か、`255 ≤ d` です。右端 = 左端 + 255 で左端 < ピクセルなら `d = 左端 + 255 − ピクセル < 255` なので `d < amt₁` で、これが限りです。

**測ったこと.**

| チェック | 内容 | 結果 |
|---|---|---|
| ネイティブのテスト（スクラッチ） | 補正の入口で止まる区間を使う `ClampSide.checkAll`、同じく `RightEdge.check` | true（3.8 秒）、true（0.7 秒） |
| ネイティブのテスト（スクラッチ） | `selCheck`。ルーチンが補正を選ぶ差 | true、`amt₁` = 16。補正を選ぶのはちょうど `d < 16`（右の補正）と `d ≥ 255`（左の補正） |
| ネイティブのテスト（スクラッチ） | `stackCheck`（`Q` までの歩きで、そこでスタックを求める） | true（1.4 秒） |
| `surface-frames-check FM2 200` | `Q` のあとで補正が走り、`Q` でマリオが左端より右にいるフレーム。そのうち右の 16 px にいるもの（`clampFar (a theorem)`）。狭めたフィールド（`stop`、`clampR`）と前のもの（`stop of round 43`、`clampR of round 43`） | 239,510 フレーム（8 組）: `Q` のあとで補正が走るのは 4,509 フレームで、そのどれでも `Q` でマリオは左端より右にいない（0、だから右の 16 px にいるものも 0）。`clampFar (a theorem)`、`stop`、`clampR`、`stop of round 43`、`clampR of round 43` の失敗 0（exit 0、1 時間 32 分） |

**ここで証明していないこと.** スクロールの処理でマリオを画面の右の 16 px から外に保つ、フレームをまたいだ画面の上の位置の限り。押し戻しは横のタイマーを 16 にし、それが動いている間スクロールは動きません。だから何度も押し戻される走り（階段の段ごとに押し戻される走り）は画面の上の位置を稼げるかもしれません。それを抑える 1 つのフレームの条件は見つけておらず、限りには地図の壁が要ります。`clampR` は、フレームをまたいでスクロールのロックが 0 であることも要ります（第 42 ラウンド）。

**第 45 ラウンド.** `Moves.stop` は `PlatformOff.UndoF` を仮定に取ります。これはこのページの `UndoP` の場合だけです。足場の場合は、新しい 1 命令のフィールド `platNo` でなくなりました（[足場の処理が走らなければ、マリオを動かした押し戻しはそのフレームの最後の押し戻し](e-2-10-3-35-PlatformOff-ja.md)）。またフィールド `moves` は前のフレームがどれも `hstep` に従うときだけ求めるので、この場合をなくす画面の上の位置の限りは押し戻しのないフレームの上でだけ要ります。そのページに、そのためのポテンシャルと、証明に要る部品があります。

**第 49 ラウンド: 画面の左端では補正はマリオの位置を変えない**（`edge_frame`）。操作できるフレームで、スクロールの処理の呼び出し `Q` でスクロールが許されず、マリオのピクセルが左端のピクセルなら、画面外のビットのルーチンは右端をマリオの 255 px 右に見ます。この ROM ではそのとき左の補正を選びます（`selCheck` はもう 1 つ求めます: `selD(255) = some 0`、`selCheck_255`）。左の補正の量は 0 で、端はマリオのピクセルなので、`Q` のあとの最初の補正の入口 `n` で補正先はマリオの位置です:

```
¬Allows(Q) ∧ pixel16(Q) = left16(Q) ∧ Q から n までに補正の入口がない ∧ pc(n) = 補正の入口  →  target(trace n) = P(trace n)
```

証明は `far_frame` の補正の場合をなぞります: ルーチンの始め `Q₂` の左端は（補正とその戻りを通って）呼び出しの次の命令の左端で、スクロールが許されないとき `ScrollRule.scroll_call` によりそれは `Q` の左端です。ルーチンはその終わりで `Y = 0` で補正の入口に来て（`ClampSide.chk_run`）、それより前の命令は補正の入口にないので、それが `n` です。フレームの部分は `SurfaceFrames.OnFrames.clampEdge` です。ファイル: `Theorems/ClampPlace.lean`（`selCheckE`、`selCheck_255`、`edge_frame`）。

**ファイル:** 新しい `Theorems/ClampPlace.lean`。`Theorems/ClampSide.lean`（`AvoidN`、`InFrameA`、`stopA`、補正の入口で止まる `pieceSY` と `pieceYA`。`side_run`、`fin_run`、`loop_run`、`chk_run` は `InFrameA` を与える）。`Theorems/RightEdge.lean`（`Places.cl`、`pieceOKA`、`piece0A`、`scroll_relA`。`scroll_rel` は主張が同じ）。`Theorems/SurfaceFrames.lean`（`Moves.stop`、`clampR`、`OnFrames.clampFarAt`、`keepAt`、`collideAt`、`readE`、`selCheck` と `stackCheck` を入れた `numbersCheck`、`Numbers.selC`、`stkC`、`AreaRun.cp`、`cs`。走査: `clampFarB`、`MovesScan.clampRight`、`clampFar`、`caseAUndoP`）。`Main.lean`: `surface-frames-check` の 3 つの数。
