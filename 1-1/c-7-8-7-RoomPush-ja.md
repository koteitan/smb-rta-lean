[← Back](README-ja.md) | [English](c-7-8-7-RoomPush.md) | [Japanese](c-7-8-7-RoomPush-ja.md)

# 部屋での移動の終わりのあとの位置: 画面の端での補正と押し戻し

ラウンド 37 まで、[ボーナス部屋をつなぐ](c-5-RoomJoin-ja.md) のフィールド `offCollide` は次を言っていました。`t0 + 1` から入るフレーム `E` まで、かたまりの上からの遅いジャンプで始まるフレームでは、移動の終わり（`PlayerSubs`）のあとのフレームの残りは、位置を保つか、1 px 戻すか、速さが 0 以下のときに 1 px 進める（`CollideP`）。[`t0` のあとの空中の速さの上限](c-7-8-6-AirMove-ja.md) は、これでそのようなフレームの動きを抑えます。

ラウンド 38 で `offCollide` はなくなりました。部屋のフレーム全体の歩きが、移動の終わりのあとの位置を、スクロール処理と当たりのルーチンの押し戻しを通して追います。残るのは 1 つの状態、移動の終わりについてのフィールド `offClamp` です。そこで画面の端での補正は何も選ばない、と言います。

ラウンド 39 で `offClamp` もなくなりました（[`t0` のあとの遅いジャンプでの画面の端での補正](c-7-8-8-RoomQuiet-ja.md)）。歩きは、知っている端が部屋の端であることも確かめます。だから `push_frame` は、部屋の端で彼のページとピクセルに対して補正が何も選ばない（`selR`）ときにも成り立ちます。`slow_run` のフレームでは、彼の位置は `selR` が何も選ばない範囲にあります。

## 証明したこと

`Q` はフレームの移動の終わり（`PlayerSubs`）、`F` はフレームの終わり、`P` は 1/256 px 単位の位置（ページ、ピクセル、小数）、`v` は速さです。

`Q` のあとで彼を動かしうるルーチンは 2 つです。スクロール処理の画面の端での補正（`KeepOnscr`）は、位置を画面の端にします。するかどうかは画面外ビットのルーチン（`ChkPOffscr`）が、彼のピクセルとページと画面の 2 つの端から選びます（`ClampSide.selM`: なし、左端、右端）。当たりのルーチンの押し戻し（`ImpedePlayerMove`）は、ぶつかった側と逆へ彼を 1 px 動かし、動かすときは速さを 0 にします。

```
CollideM(Q, F) :=  ∃ d,  (d = 0  ∨  d = −1  ∨  (d = 1  ∧  v(Q) ≤ 0))  ∧  P(F) ≡ P(Q) + 256·d   (mod 2²⁴)

push_frame :  RoomCond(M)  ∧  （M は ROM のプログラムを持つ）  ∧  ∀ j, SiteOK(trace j)  ∧  （待ちのループの外の命令はフレームの終わりの 64 ドット以上前に動く）  →
                (∀ j j',  pc(trace j) = PlayerSubs  ∧  pc(trace j') = PlayerSubs  →  j = j')
              ∧ (∀ j,  pc(trace j) = PlayerSubs  ∧  selM(trace j) = none  →  CollideM(trace j, F))
```

`push_frame` は歩き `RoomPush.checkP` の上の `after_QP` です（ファイル `Theorems/RoomPush.lean`）。歩きは `RoomMap` の抽象機械です（部屋のバイトとすべての書き込みの先がわかっている）。`RoomSpeedKeep` の速さの歩きと同じように、部屋のフレームを 1 つまるごと追い、リスト `log` に段階を持ちます。

* `[1]`: `Q` から画面外ビットのルーチンまで。どの命令も位置、速さ、画面の 2 つの端を書きません。
* 画面外ビットのルーチンで、状態を彼のページとピクセルで分けます。補正が何も選ばない組（歩きが知っている端から読む `selM`）ごとに、その組がわかった片を 1 つ作ります（`[7, x, p]`）。残りはもう 1 つの片がとります（`[9]`）。組がわかっていると、歩きはルーチンの分かれ道をすべて決めるので、補正に来ません。スクロール処理の戻りまで、どの命令も位置も速さも書きません。
* `[5, 5]`: スクロール処理の戻りから押し戻しの入口まで。どの命令も位置も速さも書かず、押し戻しの中にもありません。
* `[6, 6]`: 速さを書きうる命令のあと（プレイヤーのルーチンのあとの、時間切れの道のように）で、その前に押し戻しがないとき。どの命令も位置を書かず、押し戻しは来ません。
* `[2, 2]`: 押し戻しの中、入口からその外の最初の命令まで。入口では割り込みは待っておらず、PPU の制御のビット 7 は 0 とわかっていて、スタックの戻り先はわかっていて押し戻しの外です。
* `[3, 3]`: 押し戻しのあと。どの命令も位置を書かず、ふたたび押し戻しの中に入りません。

フレームが `Q` に来るのは高々 1 回です（`Q` のあとで `Q` にある状態は歩きを失敗させます）。押し戻しの中では終わりません。歩きは位置、速さ、端がブロックバッファ（コインの消去が書くところ）の外にあることも聞きます（`apartP`）。

本物の機械では（`after_QP`）、歩きはフレームの機械についての事実 `Phi` を運びます（`frame_of_walkC`）。これは `RoomVert.frame_of_walkV` で、ゾーンの片を事実が選ぶものです。分けるところでは、補正が何かを選ぶときだけ片 `[9]` をとります。片 `[7, x, p]` と `[5, 5]` は `Q` の位置と速さを保ちます。押し戻しの入口 `a` では機械は `Good` なので、`ImpedePosition.routine_return`（パート e）が `k ≤ 65` 命令で戻り先へ運び、`P ≡ P(a) + 256·δ`、`δ ∈ {−1, 0, 1}`、`δ = 1` は速さが 0 以下のときだけです（`positive_only`）。戻り先は押し戻しの外で、`a` のあとの外の最初の命令は戻りより遅くありません。その命令からはどの命令も位置を書きません。だからフレームは `2²⁴` を法として `P(Q) + 256·δ` で終わります。

部屋のフレームでは（`RoomJoin.lean`、`Route.lean`）:

```
InRoom.push :  C ≤ n < E  →  (Q は 1 回)  ∧  ∀ k,  pc(trace k) = PlayerSubs  ∧  selM(trace k) = none  →  CollideM(trace k, F)        (Route.Run.roomPush)
collideP_of :  C ≤ n < E  ∧  （空中か、ジャンプが始まる）  ∧  SlowAt(fm n)
               ∧  16·(A − 1) + 256 ≤ P(fm n)  ∧  P(fm n) + 16·(A − 1) + 256 < 2²⁴
               ∧  (∀ j ≥ arr n,  pc(j) = PlayerSubs  →  selM(trace j) = none)
               →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  CollideP(trace j, F)
```

ラウンド 39 から、`push_frame` と `InRoom.push` の仮定 `selM(trace k) = none` は `selM(trace k) = none ∨ selR(pg, x) = none` です。`collideP_of` の最後の仮定は、フレームの始まりでの位置の範囲です（ページ [c-7-8-8](c-7-8-8-RoomQuiet-ja.md)）。

`collideP_of`: 移動の終わりは始まりから `16·v`、`|v| ≤ A − 1`（`FrameModel.air_pathA`）なので、位置の範囲の両端から 256 以上離れています。そこでは `CollideM` は `CollideP` です。`slow_run` は `t0` のあとのフレームで、フィールド `offClamp` と一緒に `collideP_of` を使います。余白は `NumFacts.slow_low` と `slow_hi` から来ます（それらのフレームで位置は `2288 + 2048` 以上で、範囲の終わりから遠い）。その結論と、`off_arc`、`off_gap_of` の結論は変わりません。

## フィールド

なくなったもの:

```
offCollide :  ∀ n,  t0 ≤ n < E  ∧  st(vE n) = 1  ∧  vfd(vE n) ∈ F_slow  →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  CollideP(trace j, F)
```

加えたもの（`RoomRun` のフィールド、1 つの状態: 移動の終わり）:

```
offClamp :  ∀ n,  t0 ≤ n < E  ∧  st(vE n) = 1  ∧  vfd(vE n) ∈ F_slow  →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  selM(trace j) = none
```

部屋の画面（両方の端が最初のページにあり、画面はスクロールしない）では、`selM = none` は次を言います: 彼は画面のページにいて、左端より右にいて、右端の手前の最後のピクセルにいない。

`offClamp` はあらゆる点で `offCollide` より弱いわけではありません。フレームの残りについては何も聞きません。しかし彼のピクセルが画面の左端に等しいとき、補正は左端を選び、彼を動かしません。`offCollide` はそのようなフレームを許し、`offClamp` は許しません。測ったフィールドのフレームで、どちらかの端の近くにあるものはありません（下を見てください）。

新しいチェック: 歩き `RoomPush.checkP` と `apartP`（非公開の `Proof/RoomPush.lean`。ビルドは約 40 秒。`Proof/RoomJoin.lean` はこれまでどおり 160 秒）。`Route.Run.inRoom` は `ImpedePosition.check`（パート e の非公開の `impede_position_check`）もとります。`InRoom` の新しい事実: `push`。

## 測ったこと

`room-push FM2 400`（`PLACE/git` から）: 映像の部屋のフレームと、部屋の最初の操作から自分の入力の 400 の走り（`room-air-move` と同じ）。

| | |
|---|---|
| 走り | 401（映像と自分の 400） |
| 移動の終わりに来る部屋のフレーム | 150,928 |
| そのうち移動の終わりが 2 つ以上、またはそのあとの押し戻しが 2 つ以上のもの | 0、0 |
| そのうち移動の終わりのあとで補正の入口に来るもの | 0 |
| そのうち移動の終わりで補正が何も選ばないもの | 150,928 |
| その中で移動の終わりのあとで位置が変わるもの | 12,472 |
| その中で `CollideM` でないもの | 0 |
| `offClamp` のフレーム（`t0 + 1` から、遅いジャンプ） | 20,881 |
| そのうち移動の終わりで補正が何かを選ぶもの（`offClamp` に反する） | 0 |
| そのうち移動の終わりのあとで位置が変わるもの | 2,200 |
| それらのフレームの移動の終わりでの彼のピクセル | 172 から 228 px、ページ 0 |

歩き: 探索（`RoomPush.searchP`、証明の一部ではない）に失敗はなく、フレームの終わりの状態は 100 です。チェック `checkP` はネイティブで約 15 秒です（測って 13 から 25 秒、負荷による）。

## 残っていること（証明していない）

* `offClamp`: ラウンド 39 で証明し、なくなりました（[`t0` のあとの遅いジャンプでの画面の端での補正](c-7-8-8-RoomQuiet-ja.md)）。
* `offTop`（[かたまりの上から: 床までのフレーム](c-7-8-2-OffDrop-ja.md)）: 変えていません。

**ファイル。** `Theorems/RoomPush.lean`（新しい: 歩き `checkP`、`apartP`、`frame_of_walkC`、`Phi`、`phi_step`、`after_QP`、`push_frame`）。`Theorems/RoomJoin.lean`（`CollideM`、`offCollide` のかわりのフィールド `offClamp`、`InRoom.push`、`collideP_of`、`slow_run`）。`Theorems/Route.lean`（`Run.roomPush`、`Run.inRoom`）。`Main.lean`: `room-push`、`room-push-real`、非公開の `Proof/RoomPush.lean` を書くもの。`Proof/Route.lean` は歩きのチェックを `Run.inRoom` に渡します。

**再現。**
```
.lake/build/bin/smbrta room-push FM2 400        # 歩き RoomPush.checkP と、このページの事実を本物のフレームで（約 4 分）
.lake/build/bin/smbrta room-push-real FM2 400   # 本物のフレームだけ
```
