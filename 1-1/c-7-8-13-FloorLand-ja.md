[← Back](README-ja.md) | [English](c-7-8-13-FloorLand.md) | [Japanese](c-7-8-13-FloorLand-ja.md)

# `t0` より前: 床はどの落下も止め、垂直のページは 1 のまま、最初の高い立ちは着地

ラウンド 44 から（[`t0` より前: 左の壁の高いところでの立ち、そしてチェックからの床の高さ](c-7-8-12-HighStand-ja.md)）、[ボーナス部屋をつなぐ](c-5-RoomJoin-ja.md) の前のフィールド (d) `floorEnd` は定理（`RoomRun.floorEnd_of`）で、1 フレームのフィールド `floorLand` から示していました。床の高さ以下の空中から、落ちながら空中で終わるフレームは、床の高さ以下で終わる、というものです。`t0` はかたまりの右端を越えた最初のフレーム、`C` は部屋での最初の操作、`W = C + goalF + aboveF = C + 111` です。

このラウンドでは `floorLand` をなくします。新しいフィールドはありません。`floorEnd_of` はいまは部屋の歩きと ROM のチェックだけから示します。

また、1 状態のフィールド `highLeft`（ラウンド 44: `W` より前のかたまりの上面より 1 段より高い立ちは、かたまりの左の列より左にある）を、もっとせまい 1 フレームのフィールド `highLand` に置きかえます。空中からの着地で、16 px かそれより低いものだけです。`standLow_of` が要るのはそのような最初の高い立ちだけで、そこまでは走りがチェック `topRun` に従います。チェックはいまは、その走りのどの着地も 16 px かそれより低いことも求めます。

`floorLand` はそれだけでは 1 フレームの事実ではありません。フレームの始まりで垂直のページが 1 であることが要ります。画面の上の端より上（垂直のページ 0）では当たりのルーチンは何もしないので、落下は床の高さのバイトを越えて続きます。そこで証明は、高さと同じ帰納法で垂直のページを追います。`t0` より前のどのフレームも垂直のページ 1 で終わります（`RoomRun.floorHigh_of`）。ページが 1 なら、床の段への落下は着地します。これは床の段の各高さで、動きの終わりからの当たりのルーチンの歩きです（`RoomLand`）。いまは床の高さから `landY` までのどの高さでもチェックします。

## ことば

* `vE(n)`: 部屋のフレーム `n` の終わりの垂直の状態（高さ `y`、状態 `st`: 0 は立ち、1 はジャンプ中、2 は落下）。`hi(n)`: フレーム `n + 1` の始まりで垂直のページが 1。
* `y_F` = 176 px（床に立つ）。`y` が小さいほど高い。`landY` = 180 px: 床の高さに最大の落下の速さの 1 フレームを足したもの。*床の段*（*着地の窓*）: `y_F` から `landY` までの高さ。
* `falling(s)`: `s` の垂直の速さが負でない。`inWin(s)` := `falling(s) ∧ y_F ≤ y(s) ≤ landY`。
* `vstepR(s, a)`: プレイヤーのルーチンの機械で、垂直の状態 `s` と A `a` からの動きのルーチン。`vRunR(s, a)` はルーチンのあとの機械、`page(vRunR(s, a))` はその垂直のページ。`flat(y)`: `y` での立ち。
* `Q`: フレームの動きの終わり（最初の `PlayerSubs`）。
* `y_top` = 128 px（かたまりの上に立つ）。`blockP`: かたまりの左の列（64 px）。`W` = `C + 111`、`wallW` = 67。

## フィールド

なくしたもの:

```
(d') floorLand :  C ≤ n  ∧  n + 1 < t0  ∧  n + 1 < W  ∧  st(vE n) ≠ 0  ∧  y(vE n) ≤ y_F  ∧  st(vE(n + 1)) ≠ 0  ∧  falling(vE(n + 1))
                    →  y(vE(n + 1)) ≤ y_F
```

```
(e') highLeft  :  C ≤ n < t0  ∧  n < W  ∧  st(vE n) = 0  ∧  y(vE n) + 16 < y_top  →  P(n) < blockP
```

加えたもの（1 フレーム）:

```
(e'') highLand :  C ≤ n  ∧  n + 1 < t0  ∧  n + 1 < W  ∧  st(vE n) ≠ 0  ∧  st(vE(n + 1)) = 0  ∧  16 ≤ y(vE(n + 1))  ∧  y(vE(n + 1)) + 16 < y_top
                    →  P(n + 1) < blockP
```

フレーム `n + 1` での `highLeft` は `highLand` を与えるので、新しいフィールドはもっと弱いです。フィールド `sideStep`、`topStep`、`standLow`（`C + wallW` より前）、`fastTake`、`farNear` は変わりません。

## 証明したこと

部屋のフレームの新しい事実（`RoomRun.InRoom`。すでにある歩きから。`Route.Run.roomStandH`、`roomHighR`、`roomJumpH`、`roomLandW`）。入るフレームより前の各フレーム `n + 1` について:

```
standH  :  始まりで st = 0、A の新しい押しなし                                   →  終わりのページ = 始まりのページ
highR   :  空中、始まりでページ 1、vstepR が上がる                                →  終わりのページ = page(vRunR(vE n, a))
jumpH   :  踏み切り、始まりでページ 1                                             →  終わりのページ = page(vRun(flat(y), A, 覚えている速さ))
landW   :  空中、y_F ≤ y(vstepR) ≤ landY、上がらない、Q で ページ 1、page 0、x < landX   →  フレームは着地して終わる（VertAir.land）
```

* `standH`: 立ったままのプレイヤーのルーチンからの `RoomStand` の歩きは、`RoomStand.vRestS` のバイトを保ちます。その中に垂直のページがあります（`FloorLand.stand_roomH`）。
* `highR`: `RoomHigh.air_roomH`。`Q` でのページは `vRunR` のもので、`Q` から上がっているあいだはどの一歩もそれを書きません。落ちているときは、`InRoom.high`（ラウンド 24）がすでに同じことを与えます。
* `jumpH`: どの高さからでも `RoomHigh.jump_roomH`（`InRoom.highJ` は床の高さでだけでした）。
* `landW`: `InRoom.land` と同じことを床の段のどの高さでも。各高さのチェック `RoomLand.Checks` で `RoomLand.stand_at`。すべてを ROM の 1 つのチェック `FloorLand.winB` にまとめます（`landX` = 248 px より左の座標）。

定理:

```
q_posG       :  t0 < W ∧ C ≤ n ∧ n + 1 < t0  →  フレーム n + 1 の Q で  page = 0  ∧  x < landX                       (RoomRun.q_posG)
land_win     :  t0 < W ∧ C ≤ n ∧ n + 1 < t0 ∧ st(vE n) ≠ 0 ∧ hi(n) ∧ page(vRunR(vE n, a)) = 1 ∧ inWin(vstepR(vE n, a))
                  →  st(vE(n + 1)) = 0                                                                     (RoomRun.land_win)
floorHigh_of :  t0 < W  →  ∀ n ∈ [C, t0),  y(vE n) ≤ y_F  ∧  hi(n)                                     (RoomRun.floorHigh_of)
floorRuns    :  t ≤ t0 < W  ∧  （t より前に次のフレームをもつ t より前のどの立ちもチェックの段にある）
                  →  ∀ n ∈ [C, t),  y(vE n) ≤ y_F  ∧  hi(n)  ∧  (st(vE n) = 0 → 16 ≤ y(vE n))                 (RoomRun.floorRuns)
standLow_of  :  t0 < W  →  ∀ n ∈ [C, t0),  st(vE n) = 0  →  y_top ≤ y(vE n) + 16                     (RoomRun.standLow_of)
floorEnd_of  :  t0 < W  →  ∀ n ∈ [C, t0),  y(vE n) ≤ y_F                                                (RoomRun.floorEnd_of)
fall_page    :  st(s) = 2  →  page(vRun(s, a)) = page(vRun(ジャンプの力と起点だけ違う s, a))                 (OffStand.fall_page)
```

`q_posG`: フレーム `n + 1` はかたまりの右端より左で終わり（`first`）、その動きの終わりはフレームの終わりより多くて 1 px 右で、かたまりの右端の 1 px 右は `landX` より左です（新しいチェック `Checks.landG`: `goalP + 256 ≤ 256·landX`）。

**`floorHigh_of` の議論**（`TopBand.floor_of_runs`）。最初の操作からの帰納法で、`offTop_of_runs` と同じです。フレーム `n` での不変条件: `y(vE n) ≤ y_F`、`hi(n)`、そして空中なら `vE(n)` は `SimF` を除いてチェック `topRun` の組です。

* 最初の操作: `vStart` の状態で、チェックの入り口です。`hi(C)` は `StartAt.high` から。
* 空中から（`InRoom.air`: `vstepR` かその着地）。終わりのページは `page(vRunR)` です。落ちているときは `InRoom.high`、上がるときは `highR`。チェックはどの組にも `page(vRunR) = 1` を求め（`pgR`）、落下ではジャンプの力と起点だけ違う状態は同じページを与えます（`fall_page`）。`vstepR` が床の段に落ちるなら、フレームは着地します（`land_win`）。だから空中のままのフレームはチェックの次の組で、`y_F` 以下です。着地は着地の高さで終わり、`y_F` 以下です。
* 立ちから: 立ったままか、もっと低く着地し、ページを保ちます（`InRoom.stand`、`standH`）。あるいは降りる（ページを保つ）か踏み切ります（`jumpH`。チェックは立ちの段のどの踏み切りのあとにもページ 1 を求めます、`jumpPageOK`）。どちらもチェックの入り口です。

`floorHigh_of` は `t = t0` での `floorRuns` です。その立ちの段は `standLow_of` から来ます。

**`standLow_of` の議論。** `t0 < W` より前に、かたまりの上面より 1 段より高い立ちがあるとし、その最初のものをフレーム `n₀` とします。`n₀ < C + wallW` なら、フィールド `standLow` がそれを除きます。そうでなければ、`n₀` より前のどの立ちもチェックの段（112 px から下）にあるので、`t = n₀ + 1` で `floorRuns` が使えます。`n₀` での立ちは 16 px かそれより低いです（チェックの走りの着地はそうで、立ちは高さを保つ）。フレーム `n₀` は立ちが続いたもの（高さを保つので、`n₀` より前の高い立ちになる）でも踏み切り（踏み切りは立たない）でもないので、空中からの着地です。だから `highLand` は `P(n₀) < blockP` を与え、最高速で `P(t0) ≤ P(n₀) + 16·top·(t0 − n₀) < blockP + 16·top·43 ≤ goalP`（`move_top_sum`、`high_back`）。これは `past` に反します。

**`highLand` を証明していない理由。** 部屋の地図では、かたまりの右端より左で、かたまりの上面より 1 段より高いブロックは、左の壁の列のものと、部屋のいちばん上の段のものです。いちばん上の段での立ち（0 px）はかたまりの左の列より右になるので、`highLeft` は地図の 1 状態の事実ではありません。`highLand` は 0 px を除きます。ほかの高さでは、歩き `RoomWall.check1X`（動きの終わりから当たりのルーチンを通る）で、動きの終わりの座標が 60 px から先なら落下は着地しないと示せるはずです（それより左なら、フレームはどのみちかたまりの左の列より左で終わる）。しかしそこでは、当たりのルーチンが読むマスに、かたまりの列の上の部屋のコインが入ります。`RoomWall` の歩きは、コインでないマスだけで地図から値をとります（`cellsOKW`）。`RoomBlocks.Solid` はコインのマスについて何も言いません。証明には、ブロックのバッファのコインのマスがコインか何もないかを持つという事実（コインの消去はほかのものを書かない）が要りますが、それを持つ歩きはまだありません。

**チェック `topRun`**（`TopBand.airRunB`。非公開の `Proof/TopBand.lean` でネイティブに計算）。このラウンドから:

* 閉包は床の段への落下を残しません（`inWin` つきの `TopBand.nextP`）。そのようなフレームは着地します。
* どの組にも `floorOKP` を求めます。`y_F` 以下にあり、次の各フレーム（A ありとなし）はルーチンのあとで垂直のページ 1 で、`y_F` 以下で終わるか床の段に落ち、その着地は `y_F` 以下です。
* `jumpPageOK`: 立ちの各段からの踏み切りは、どの覚えている速さでも、ルーチンのあとで垂直のページ 1 です。
* 次のどのフレームの着地（高さの下の 4 ビットを消したもの）も 16 px かそれより低い（`yC` = 16 の `floorOKP`）。

切らないと、閉包には `landY` より下に落ちる次のフレームがあります。ジャンプの状態で落ちている 176 px の組から 181 px へ（72 個）。本当のフレームはそのような組から来ません。176 px で落ちているとフレームは着地します。切ると、`landY` より下に落ちる次のフレームはありません。

`offTop_of_steps` も同じ閉包を使います。そこで空中のままのフレームは床の段への落下ではありません。`floorHigh_of` からのページで `land_win` です。

`OffStand.keepOK` の 2 つの機械の歩き（落下での動きのルーチン、ジャンプの力と起点を変えて）は、垂直のページが両方で同じことも求めます（`OffStand.sameK`）。これが `fall_page` を与えます。そのため歩きは、横の部分をまたぐ回り道として、垂直のページを保つもの（`OffStand.detoursP`、`OpenVert.detoursH` と同じ）をとります。前の回り道では、そのあとでページがわからず、チェックは偽になります。

## 測ったこと

`room-top-band`（チェックをネイティブに、このラウンドの測りつき）:

| | ラウンド 45（切らない） | ラウンド 46（切る） |
|---|---|---|
| 閉包の組 | 178,126 | 171,400 |
| `y_F` より下に落ちる次のフレーム | 22,324、177 px から 181 px | 12,008、177 px から 180 px |
| そのうち `landY` より下（181 px） | 72、状態 1 の 176 px の組から | 0 |
| 垂直のページ 1 でない次のフレーム | 0 | 0 |
| 段（7 から 11）からの踏み切りでページ 1 でないもの | 0 | 0 |
| 次のフレームのいちばん高い高さ | 29 px | 29 px |
| `topRunB` | true（ネイティブに 367 s） | true（負荷のある機械でネイティブに 451 s） |

床の段の各高さ（176 px から 180 px、248 px より左の x）での `RoomLand` の着地のチェック: すべて true、それぞれネイティブに約 0.9 s。見張りつきの部屋の歩き: true。

このラウンドでなくしたフィールドと残したフィールドは、下のチェックのコマンドで測りました。これらは `floorLand`（いまは定理）、`standLow`、`highLeft`、`fastTake`、`farNear` を、それぞれが求めるフレームで数えます:

| コマンド（最後の編集のバイナリ） | 走り | `t0 < W` のもの | `floorLand`、`standLow`（`C + 67` より前）、`highLeft`、`fastTake`、`farNear` に反するもの |
|---|---|---|---|
| `room-early FM2 3000` | 3000 | 1235 | 0 |
| `room-top-end FM2 300` | 3601 | 8 | 0 |
| `room-wall-top FM2 3000 700` | 3000 | 0 | 0 |
| `room-top-probe FM2 400` | 4992 | 0 | 0 |
| `room-wall-climb FM2 3000 900` | 3000 | 0 | 0 |
| `room-high-search FM2 111 3 150` | 150 の出発点 | （高い立ち 298、`W` より前に 260、最初は `C + 98`、どれも x 13 px） | 0 |

これらのフレームで `highLeft` が成り立つので、それが与える `highLand` も成り立ちます。チェックの 38 のコマンドはどれも exit 0 です。

## 残ったこと（証明していない）

* `C + 67` より前のフレームでの `standLow`（ラウンド 44）: かたまりの上面より 1 段より高い立ちまでのフレーム数の下限。測った走りでは最初のものはフレーム `C + 98` です。
* `highLand`（新しい、1 フレーム）: 上を見てください。測った走りでは高い立ちはどれも左の壁の列にあるので（ラウンド 44）、そこでは成り立ちます。上のコマンドは `highLeft` を数え、それが `highLand` を与えます。
* `farNear`、`fastTake`、`sideStep`、`topStep`（1-1-c-7-8）は変わりません。

**ファイル。** `Theorems/FloorLand.lean`（新しい: `stand_frameH`、`stand_roomH`、`checksB`、`winB`、`win_spec`）。`Theorems/TopBand.lean`（`inWin`、`nextP` は床の段への落下を切る、`airRunB` で `floorOK` のかわりに `floorOKP`、`rowsOf`、`jumpPageOK`。垂直のページと `yC` 以下の立ちつきで `hfloor` のない `floor_of_runs`。`offTop_of_runs` は空中のままのフレームに床の段への落下がないことを求める）。`Theorems/RoomJoin.lean`（フィールド `floorLand` と `highLeft` はなくなり、`highLand` が新しい。`InRoom.standH`、`highR`、`jumpH`、`landW`。`Checks.landG`。`pgR`、`pjR`。ページと窓と `yC` つきの `topRunB`、`topRunV`。`q_posG`、`land_win`、`rowF0`、`floorRuns`、`floorHigh_of`。それらからの `standLow_of` と `floorEnd_of`。`offTop_of_steps`）。`Theorems/OffStand.lean`（垂直のページつきの `sameK`、`detoursP`、`fall_page`）。`Theorems/Route.lean`（`Run.roomStandH`、`roomHighR`、`roomJumpH`、`roomLandW`。`Run.inRoom` は床の段の着地のチェックをとる）。`Main.lean`: 非公開の `Proof/RoomLand.lean` に `room_land_win`（`winB`）、非公開の `Proof/RoomJoin.lean` に `landG`、非公開の `Proof/Route.lean` は `FloorLand.win_spec room_land_win` を渡す。`room-top-band` はこのラウンドの測りを出す。ゲームのデータはありません。

**再現。**
```
.lake/build/bin/smbrta room-top-band      # チェック topRun をネイティブに、切るものと切らないものの閉包、ページ、着地のチェック（約 20 分）
```
