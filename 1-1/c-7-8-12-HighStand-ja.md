[← Back](README-ja.md) | [English](c-7-8-12-HighStand.md) | [Japanese](c-7-8-12-HighStand-ja.md)

# `t0` より前: 左の壁の高いところでの立ち、そしてチェックからの床の高さ

**ラウンド 46**（項目 1-1-c-7-8-13、[`t0` より前: 床はどの落下も止め、垂直のページは 1 のまま](c-7-8-13-FloorLand-ja.md)）: このページのフィールド `floorLand` はなくなり、新しいフィールドはありません。`floorEnd_of` は `floorHigh_of` から示します。フィールド `highLeft` は、もっとせまい 1 フレームのフィールド `highLand`（16 px かそれより低い空中からの着地だけ）に置きかわります。下の文はラウンド 44 のものです。

ラウンド 43 から（[`t0` より前: 左の壁を登ること、そして 6 つのフィールドは部屋の最初の `goalF + aboveF` フレームだけ](c-7-8-11-WallClimb-ja.md)）、[ボーナス部屋をつなぐ](c-5-RoomJoin-ja.md) のフィールド (d) `floorEnd` と (e) `standLow` は `W = C + goalF + aboveF = C + 111` より前のフレームでだけ求めていました。`t0` はかたまりの右端を越えた最初のフレーム、`C` は部屋での最初の操作です。

**(e) `standLow` は本当の走りの `W` より前のフレームで偽です。** 走りは `C + 111` より前に、左の壁の列で、かたまりの上面より 1 段より高いところに立てます。見つけた最初のものは、フレーム `C + 98` に 96 px で立ちます。やり方は、かたまりの上の左端に立ち、左へジャンプし、まだ 112 px より上にいるうちに左の壁の列に降りることです。これまでの測るコマンドはこれを見つけていませんでした。`room-top-probe` はかたまりの上の立ちのあとに Left を押さず、`room-wall-top`（ラウンド 43）の 112 px より上の最初の立ちはフレーム `C + 120` です。

そこでこのラウンドでは、(e) を `C + wallW` より前のフレームでだけ求めます（`wallW` = 67）。そして 1 状態のフィールド `highLeft` を加えます。そのような高い立ちは、かたまりの左の列より左にある、というものです。最高速で動いても、`C + 67` 以後にそこに立つ走りは `C + 111` より前にかたまりの右端を越えられません。だから `t0 < W` なら、(e) の前の形は `t0` より前のどのフレームでも成り立ちます。これはいまは定理です（`RoomRun.standLow_of`）。

(d) `floorEnd` は `W` より前の測ったどのフレームでも成り立ちました。このラウンドの走りでは、`C + 121` まで画面の上の端より上のフレームはありません。これもいまは定理です（`RoomRun.floorEnd_of`）。かわりに、もっと弱い 1 フレームのフィールド `floorLand` があります。床は落下を止める、というものです。チェック `topRun` は、(e) が許す立ちからの空中のどの走りも画面の上の端を越えて上がらないことも求めます（`TopBand.floorOK`）。

## ことば

* `vE(n)`: 部屋のフレーム `n` の終わりの垂直の状態（高さ `y`、状態 `st`: 0 は立ち、1 はジャンプ中、2 は落下）。`P(n)`: フレーム `n` の終わりの位置（1/256 px）。
* `y_top` = 128 px（かたまりの上に立つ）、`y_F` = 176 px（床に立つ）。`y` が小さいほど高い。画面の上の端より上では、高さのバイトが一周して `y_F` より大きくなります。
* `blockP`: かたまりの左の列（64 px）。`goalP`: かたまりの右端（173 px）。`16·top` = 2.5 px、1 フレームの最高速。
* `falling(s)`: `s` の垂直の速さが負でない。
* *高い立ち*: `st = 0 ∧ y + 16 < y_top`、かたまりの上面より 1 段より高い立ち（画面で 96 px かそれより上）。
* `W` := `C + goalF + aboveF` = `C + 111`。`wallW` = 67。

## フィールド

なくしたもの:

```
(d)  floorEnd  :  C ≤ n < t0  ∧  n < W  →  y(vE n) ≤ y_F
```

せばめたもの（窓 `n < W` が `n < C + wallW` になる）:

```
(e)  standLow  :  C ≤ n < t0  ∧  n < C + wallW  ∧  st(vE n) = 0  →  y_top ≤ y(vE n) + 16
```

加えたもの（1 状態、1 フレーム）:

```
(e') highLeft  :  C ≤ n < t0  ∧  n < W  ∧  st(vE n) = 0  ∧  y(vE n) + 16 < y_top  →  P(n) < blockP
(d') floorLand :  C ≤ n  ∧  n + 1 < t0  ∧  n + 1 < W  ∧  st(vE n) ≠ 0  ∧  y(vE n) ≤ y_F  ∧  st(vE(n + 1)) ≠ 0  ∧  falling(vE(n + 1))
                    →  y(vE(n + 1)) ≤ y_F
```

`highLeft` とせばめた `standLow` は、前の `standLow` から出ます（`W` より前に高い立ちがなければ、`highLeft` が求めるものはありません）。`floorLand` は `floorEnd` から出ます（その結論は `n + 1` での `floorEnd` です）。だから新しいフィールドは、合わせて前のものより弱い。前の `standLow` は偽で、新しいフィールドは測ったどのフレームでも成り立ちます（下）。

## 証明したこと

```
move_top_sum   :  C ≤ n  ∧  n + d ≤ t0  →  P(n + d) ≤ P(n) + 16·top·d                          (RoomRun.move_top_sum)
standLow_of    :  t0 < W  →  ∀ n ∈ [C, t0),  st(vE n) = 0  →  y_top ≤ y(vE n) + 16             (RoomRun.standLow_of)
floorEnd_of    :  t0 < W  →  ∀ n ∈ [C, t0),  y(vE n) ≤ y_F                                        (RoomRun.floorEnd_of)
floor_of_runs  :  floorOK つきのチェック、floorLand、offTop_of_runs と同じフレームの事実  →  t0 より前のどのフレームも y_F 以下     (TopBand.floor_of_runs)
high_back      :  wallW < goalF + aboveF  ∧  blockP + 16·top·(goalF + aboveF − 1 − wallW) ≤ goalP       (NumFacts.high_back、チェック)
```

`offTop_of_steps`（だから `topEnd_of_steps`、`off_gap_of`、`entry_ge` も）は、2 つのフィールドのかわりに `standLow_of` と `floorEnd_of` を使います。

**`standLow_of` の議論.** `t0 < W` で、`t0` より前のフレーム `n` の立ちをとります。`n < C + wallW` なら、フィールド `standLow` が下限をくれます。そうでないとき、高い立ちだとします。すると `highLeft` が `P(n) < blockP` をくれます。どのフレームも彼を右へ多くて `16·top` しか動かさない（`move_top_of`）ので、`P(t0) ≤ P(n) + 16·top·(t0 − n)` です。ここで `t0 − n ≤ goalF + aboveF − 1 − wallW` = 43 フレームで、`high_back` は `blockP + 16·top·43 ≤ goalP` をくれます（64 px + 43 · 2.5 px = 171.5 px ≤ 173 px）。だから `P(t0) < goalP` で、`past`（`goalP ≤ P(t0)`）に反します。

**`floorEnd_of` の議論.** チェック `topRun` は、(e) が許す段（112 px から床まで）の立ちからの空中の走り、そこから落ちる走り、最初の操作からの走りを追います（`TopBand.airRunB`）。このラウンドから、その閉包のどの組にも `floorOK` も求めます。組は `y_F` 以下で、次の各フレーム（A ありとなし）は `y_F` 以下で終わるか落ちていて、その着地の高さ（高さの下の 4 ビットを消したもの）は `y_F` 以下である、というものです。画面の上の端を越えて上がるフレームは、落ちずに `y_F` より上で終わります。だから `floorOK` は、チェックのどの走りもそうしないと言います。最初の操作からの帰納法で（`TopBand.floor_of_runs`）、`offTop_of_runs` と同じように: 空中のフレームは `SimF` を除いてチェックの組です。空中の次のフレームは `floorOK` で `y_F` 以下か、落ちていて、そのときは `floorLand` がそれをくれます。着地はその着地の高さで終わります（`InRoom.air`、`floorOK`）。立ちはそのままか、もっと低く着地します（`InRoom.stand`）。立ちからのフレームは踏み切りかそこから落ちるもので（`InRoom.jump`、`InRoom.stand`）、チェックの入口で、`y_F` 以下です。`t0 < W` なら、`standLow_of` が立ちの段をくれます。

チェック `topRun` はこれまでどおり非公開の `Proof/TopBand.lean` でネイティブに計算します。`floorOK` は各組の次の 2 つのフレームを 1 度見るだけです。`room-top-band`: 真で、`floorOK` に反する組はありません（負荷の高い機械でネイティブに 483 秒。ラウンド 42 は約 190 秒）。

## 測ったこと

新しいコマンド `room-high-search FM2 lim fam [maxL]`（測るだけ）は *発射台* をとります。部屋の最初の操作から `C + lim` までの、族 `fam` の走りの立ちで、動きが読むバイトが同じものはまとめ、フレームの順に、最初の `maxL` 個です。族は: 1 映像の立ち。2 `room-top-probe` の族の床でない立ち。3 最初の落下（Right、B ありかなし、または何もなし）、床で右へ歩き、ジャンプ（A を 1 から 32 フレーム、Right を 0 から 30 フレーム、そのあと何もなしか Right）、次の床でない立ちまで。4 最初の落下での左の壁の立ち（何もなしか Right を 0 から 20 フレーム、そのあと Left）。各発射台から: 地面で Left と B を `w` フレーム（0 から 32）、A の新しい押しを `hA` フレーム（1 から 32）、空中で Left と B（左の壁の列の立ちからは先に Right を 0 から 20 フレームも）、次の立ちまで。高い立ちのあとはもう 1 回ジャンプ（A を押したまま、Left と B）して `C + lim + 10` まで。

前の (e) を破るやり方は、まず族 2 で見つけました（その 5,906 個の発射台のうち 50 個のあと）。フレーム `C + 74` にかたまりの左の側面の 144 px に立ち（x 51 px、速さ 0）、Left でジャンプすると、フレーム `C + 110` に左の壁の列の 96 px と 80 px に立ちます。族 3 でいちばん早いのは、かたまりの上の左端の立ちからです:

* 最初の落下を Right と B で床まで（フレーム `C + 34`）、Right と B をあと 2 フレーム、A を 10 フレーム押してジャンプ、Right と B を 12 フレーム、そのあと B だけで、フレーム `C + 54` にかたまりの上の左端に立つ（x 52 px、速さ 1 フレーム 0.25 px）;
* そこから A を 30 フレーム、Left と B: フレーム `C + 98` に左の壁の列の 96 px に立つ（x 13 px）。

| `room-high-search`（最後の変更のバイナリ） | 発射台 | 高い立ち | そのうち `W` より前 | いちばん早いもの（フレーム: 高さ） | 新しいフィールドに反する |
|---|---|---|---|---|---|
| `FM2 111 3 150` | 150 | 298 | 260 | `C + 98`: 96 px。`C + 102`: 64、80、96 px | 0 |
| `FM2 111 1`（映像の立ち） | 7 | 4 | 0 | `C + 119`: 80 px（映像の `C + 52` のかたまりの上の立ち、右へ動いている、から） | 0 |
| `FM2 111 4`（最初の落下での左の壁の立ち） | 1 | 0 | 0 | なし | 0 |

これらの走りでは、高い立ちはどれも 16 px より左、左の壁の列にあり（書き出したものはどれも x 13 px）、`C + 121` まで垂直のページが 1 でないフレームはなく（高い立ちのあとにもう 1 回ジャンプ）、8 px から 11.5 px で始まって 8 px より左で終わるフレームもありません。`FM2 111 3 150` の高い立ちのフレームごとの数: `C + 98` 1、`C + 99` 5、`C + 100` 3、`C + 101` 1、`C + 102` 3、`C + 103` 19。`W` より前のフレームで前の (e) に反するもの: 260 フレーム。

これまでのラウンドのコマンドは、このラウンドから新しいフィールドを、それらが求めるフレームで数えます（`wallW` つきの `topBandCount`）。`standLow`、`highLeft`、`floorLand` に反する数はどれも 0 です:

| コマンド | 走り | `t0 < W` のもの | 新しいフィールドに反する |
|---|---|---|---|
| `room-early FM2 3000` | 3000 | 1235 | 0 |
| `room-top-end FM2 300` | 3601 | 8 | 0 |
| `room-wall-top FM2 3000 700` | 3000 | 0 | 0（窓なしで前の (e) に反するもの: 99 フレーム、どれも `W` よりあと） |
| `room-top-probe FM2 400` | 4992 | 0 | 0 |
| `room-wall-climb FM2 3000 900` | 3000 | 0 | 0 |

`floorOK` つきのチェック `topRun` をネイティブに（`room-top-band`）: 真。入口 11,521（ちがうもの 10,256）、閉包の組 178,126、`floorOK` に反するものはなし。組の次のフレームのいちばん高いところは 29 px で、チェックのどの走りも画面の上の端を越えて上がりません。

## 残っていること（証明していない）

* `C + 67` より前のフレームでの `standLow` と、`C + 111` より前のフレームでの `highLeft`。どちらも 1 状態についてで、測ったどのフレームでも成り立ちます。`highLeft` は `W` より前のフレームでの部屋の地図と当たり判定のルーチンの事実です。部屋の地図では、かたまりの右端より左で、かたまりの上面より 1 段より高いブロックは、左の壁の列と、かたまりの上の画面のいちばん上の列のブロックだけで、そのいちばん上の列に立てるのは画面の上の端より上からだけです。`C + 67` より前の `standLow` は、測った走りで 31 フレームの余裕で成り立ちます（最初の高い立ちは `C + 98`）。証明には左の壁へのジャンプの横の動きが要ります。
* `floorLand`: 床は落下を止めます。これは `t0` より前のどの横の位置でも、床の段での当たり判定のルーチンの事実です。`InRoom.land` は最初の落下の着地の高さ `landY` でだけそれを持っています。
* 1-1-c-7-8 のほかのフィールド（`W` より前のフレームでの `sideStep`、`topStep`、`fastTake`、そして `farNear`）は変えていません。

**ファイル.** `Theorems/RoomJoin.lean`（フィールド `floorEnd` はなくなった。`floorLand` と `highLeft` を加えた。`standLow` は `C + wallW` より前で求める。`Nums.wallW`、`NumFacts.high_back`。新しい定理 `move_top_sum`、`standLow_of`、`floorEnd_of`。`offTop_of_steps` はそれらを使う）。`Theorems/TopBand.lean`（`floorOK` を `airRunB` が求める。`airRun_spec` がそれをくれる。新しい定理 `floor_of_runs`）。`Main.lean`: 非公開の `Proof/RoomJoin.lean` の生成器に数 `wallW := 67` とチェック `high_back`。コマンド `room-high-search`（新しい、測るだけ）。`topBandCount` は `wallW` を渡されると新しいフィールドを数える（コマンド `room-top-end`、`room-top-probe`、`room-wall-climb`、`room-wall-top`、`room-early` が渡す）。`room-top-band` は `floorOK` に反する組を数える。ゲームのデータはありません。

**再現.**
```
.lake/build/bin/smbrta room-high-search FM2 111 3 150     # かたまりの上の左端の立ち、そこから左の壁へのジャンプ（空いた機械で約 8 分、負荷の高い機械で約 65 分）
.lake/build/bin/smbrta room-high-search FM2 111 1         # 映像の立ち（約 4 分）
.lake/build/bin/smbrta room-high-search FM2 111 4         # 最初の落下での左の壁の立ち（約 1 分）
.lake/build/bin/smbrta room-top-band                      # チェック topRun をネイティブに、floorOK つきで（8 から 15 分）
```
