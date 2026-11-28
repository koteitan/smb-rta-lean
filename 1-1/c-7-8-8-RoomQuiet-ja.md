[← Back](README-ja.md) | [English](c-7-8-8-RoomQuiet.md) | [Japanese](c-7-8-8-RoomQuiet-ja.md)

# `t0` のあとの遅いジャンプでの画面の端での補正

ラウンド 38 では、[ボーナス部屋をつなぐ](c-5-RoomJoin-ja.md) のフィールド `offClamp` が次を言っていました。`t0 + 1` から入るフレーム `E` まで、かたまりの上からの遅いジャンプで始まるフレームでは、移動の終わり（`PlayerSubs`）で画面の端での補正は何も選ばない。[部屋での移動の終わりのあとの位置](c-7-8-7-RoomPush-ja.md) は、そのようなフレームの残りが位置に何をするかを抑えるのに、これを使います。

ラウンド 39 で `offClamp` はなくなりました。かわりのフィールドはありません。それらのフレームで彼の位置は両側から抑えられ、部屋の端では、その範囲で補正は何も選びません。

## 証明したこと

`Q` はフレームの移動の終わり、`P` は 1/256 px 単位の位置、`A` は速さの空中のしきい、`goalP` はかたまりの右の端、`aboveS` はかたまりの上からの遅いジャンプが床に着くまでのフレームの数です。`selM(Q)` は補正の選び（`ClampSide.selM`、パート e）です。彼のピクセルとページ、画面の 2 つの端のピクセルとページを読みます。

**1. 部屋の端での補正の選び。** `selR(pg, x)` は、ページ `pg`、ピクセル `x` に対する補正の選びです。端は部屋の参照の機械（部屋の歩きの機械、`RoomJoin.edgesRef`）のものです。部屋はスクロールしません。左端は 0 px、右端は 255 px で、どちらもページ 0 です。プログラムで組を並べると、`selR(pg, x) = none` となるのはちょうどページ 0 で `1 ≤ x ≤ 239` のとき（239 組）です。0 px、240 px 以上、ほかのページでは補正は端を選びます。証明はこの一覧を使いません。使うのは下の範囲だけです。

**2. 歩きは端を知っている。** 移動の終わりからの部屋のフレーム全体の歩き（`RoomPush.checkP`）は、画面外ビットのルーチンで状態を彼のページとピクセルで分けていました。そこで端がわかっていることも求めていました。ラウンド 39 からは、わかっている端が部屋の端であることも求めます（`RoomPush.edgesR`。ほかの端の状態は歩きを失敗させます）。`Q` からそのルーチンまで、どの命令も位置も端も書きません。だから:

```
push_frame :  （ラウンド 38 のフレームの条件）  →
                （Q に来るのは高々 1 回）
              ∧ ∀ j,  pc(trace j) = PlayerSubs  ∧  (selM(trace j) = none  ∨  selR(pg(trace j), x(trace j)) = none)  →  CollideM(trace j, F)
```

新しい場合は片 `[9]`（画面外ビットのルーチンで補正が何かを選ぶ）です。そこで部屋の端がわかっているので、そこでの `selM` はそこでの彼の組の `selR` で、その組は `Q` での彼の組です。`InRoom.push` と `Route.Run.roomPush` は部屋のフレームで同じことを言います。

**3. 範囲。** 数についての 2 つの事実（`NumFacts`、ROM で確かめる）:

```
quiet_slow :  ∀ x ∈ [0, 255],  256·x + 255 ≥ goalP − 2288·aboveS  ∧  256·x < goalP + 16·(A − 1)·aboveS  →  selR(0, x) = none
quiet_page :  goalP + 16·(A − 1)·aboveS ≤ 2¹⁶
```

`selR_window` はこれを機械についての文にします:

```
selR_window :  goalP − 2288·aboveS ≤ P(M) < goalP + 16·(A − 1)·aboveS  →  selR(pg(M), x(M)) = none
```

部屋の数では、範囲はページ 0 の 65 px から 190 px です。1 から 239 px の十分内側です。

**4. 遅いジャンプのフレーム。** `slow_run` は、`t0 − 1 = D` から入るまでのフレーム `D + i` を `i` の帰納法で追います。`1 ≤ i < aboveS` では、帰納法がすでに次を与えます:

```
goalP ≤ P(D + i) + 2288·i                           （どのフレームも彼を左へ高々 16·(A − 1) + 256 ≤ 2288 動かし、P(t0) ≥ goalP）
P(D + i) ≤ P(D) + 16·(A − 1)·i  <  goalP + 16·(A − 1)·i     （slow_sumTo: それより前のどのフレームも彼を右へ高々 16·(A − 1) 動かす。P(D) < goalP）
```

だからフレームの始まりは範囲の `16·(A − 1)` 以上内側です（`A ≤ 128` なので `16·(A − 1) ≤ 2032 ≤ 2288`）。移動の終わりでは `P(Q) = P(始まり) + 16·v`、`|v| ≤ A − 1`（`FrameModel.air_pathA`）なので、`Q` は範囲の中にあり（`window_step`）、そこで `selR` は何も選びません:

```
collideP_of :  C ≤ n < E  ∧  （空中、またはジャンプが始まる）  ∧  SlowAt(fm n)
               ∧  16·(A − 1) + 256 ≤ P(fm n)  ∧  P(fm n) + 16·(A − 1) + 256 < 2²⁴
               ∧  goalP − 2288·aboveS + 16·(A − 1) ≤ P(fm n)  ∧  P(fm n) + 16·(A − 1) < goalP + 16·(A − 1)·aboveS
               →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  CollideP(trace j, F)
```

仮定の最後の行が、ラウンド 38 の仮定「どの移動の終わりでも `selM = none`」のかわりです。`slow_run`、`off_arc`、`off_gap_of`、`route_1_1`（`1748 + j ≤ L`）の結論は変わりません。ラウンド 43 から、`slow_run`、`off_arc`、`off_gap_of` は `t0 < C + 111`（`C + goalF + aboveF`）をとります。これで足ります。`t0 ≥ C + 111` の走りには部屋の事実がいりません。そのとき `entry_ge` は `t0 ≤ E` から出ます（[`t0` より前: 左の壁を登ること、そして 6 つのフィールドは部屋の最初の `goalF + aboveF` フレームだけ](c-7-8-11-WallClimb-ja.md)、項目 1-1-c-7-8-11）。

`collideP_of` の計算は、ふつうの整数についての 2 つの補題（`window_step`、`collide_tail`）にあります。`collideP_of` の文脈での `omega` は 1 つにつきカーネルで約 8 秒かかります。この補題で、公開の `RoomJoin.lean` のチェックは 128 秒、メモリは高々 6.6 GB です（ラウンド 38: 133 秒、7.7 GB）。

## フィールド

なくなったもの:

```
offClamp :  ∀ n,  t0 ≤ n < E  ∧  st(vE n) = 1  ∧  vfd(vE n) ∈ F_slow  →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  selM(trace j) = none
```

加わったもの: なし。新しいのは ROM のチェック `NumFacts.quiet_slow` と `quiet_page`（非公開の `Proof/RoomJoin.lean`）で、歩き `RoomPush.checkP` は分けるところで 1 つ多く求めます（非公開の `Proof/RoomPush.lean`。`Route.Run.inRoom` は前と同じチェックをとります）。

`offClamp` は、`t0 + 1` からの `st = 1` で遅い落ちる力のどのフレームでも、どの速さでも `selM = none` を求めていました。証明が要るのは `slow_run` のフレームだけで、そこでは速さは `A` より小さいままです。そこでは証明しました。

## 測ったこと

`room-push FM2 400`（`PLACE/git` から）: ムービーの部屋のフレームと、部屋の最初の操作からの自分の入力の 400 の走り（`room-air-move` と同じ）。

| | |
|---|---|
| 部屋の端（左のピクセルとページ、右のピクセルとページ） | 0 px と 255 px、どちらもページ 0 |
| `selR` が何も選ばない組 | 239: ページ 0、1 から 239 px |
| `quiet_slow` の範囲（aboveS = 12） | 65 から 190 px。`quietSlow` は真、`quiet_page` は真 |
| 歩き: `searchP` の失敗、フレームの終わりの状態 | 0、100。`checkP` は真、ネイティブで負荷により 14 から 27 秒 |
| 移動の終わりに来る部屋のフレーム | 150,928 |
| そのうち `selR` が `selM` と違うもの | 0 |
| そのうち `selR` が何も選ばないもの、その中で `CollideM` でないもの | 150,928、0 |
| もとのフィールド `offClamp` のフレーム（`t0 + 1` から、遅い落ちる力） | 20,881（移動の終わりのピクセル 172 から 228 px） |
| `slow_run` の範囲のフレーム（`t0 + 1` から、遅い落ちる力、`SlowAt`、始まりが範囲の `16·(A − 1)` 以上内側） | 3,509 |
| そのうち移動の終わりが範囲の外か、`selR` が none でないもの | 0（ピクセル 172 から 190 px） |

## 残ること（証明していない）

* `offTop`（[かたまりの上から: 床までのフレーム](c-7-8-2-OffDrop-ja.md)）: `t0` の前の最後の立ちはかたまりの上で、そのあとの空中のフレームは上面より上にある。変えていません。

**ファイル。** `Theorems/RoomJoin.lean`（`selE`、`edgesRef`、`selR`、`quietSlow`、`NumFacts.quiet_slow`、`quiet_page`、`InRoom.push`、`selR_window`、`window_step`、`collide_tail`、`collideP_of`、`slow_sumTo`、`slow_run`。フィールド `offClamp` を除いた）。`Theorems/RoomPush.lean`（`Spots.e0`..`p1`、`edgesR`、`split`、`PhiL`、`selM_ref`、`phi_step`、`after_QP`、`push_frame`）。`Theorems/Route.lean`（`Run.roomPush`）。`Main.lean`: 非公開の `Proof/RoomJoin.lean` の生成の `room_nums` の 2 行、`room-push` は組、範囲、上のフレームを出す。

**再現。**
```
.lake/build/bin/smbrta room-push FM2 400        # 組、範囲、歩き RoomPush.checkP、このページのフレーム（約 3 分）
```
