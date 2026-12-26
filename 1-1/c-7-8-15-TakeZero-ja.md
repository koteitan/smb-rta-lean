[← Back](README-ja.md) | [English](c-7-8-15-TakeZero.md) | [Japanese](c-7-8-15-TakeZero-ja.md)

# `t0` より前: 速さ 0 からの踏み切りは遅いか速さ 0 で終わり、2 つの一歩のフィールドはかたまりの左の列の近くでだけ

ラウンド 48（[`t0` より前: 踏み切りのフィールドは 112 と 144 px からの踏み切りでだけ、2 つの一歩のフィールドは垂直のページ 1 でだけ](c-7-8-14-TakeRows-ja.md)）は、[ボーナス部屋をつなぐ](c-5-RoomJoin-ja.md) のフィールドのうち `RoomRun.offTop_of_steps` だけが使う 3 つを残しました: `fastTake`、`sideStep`、`topStep` です。ラウンド 49 はどれもより少なく求めます。

* `fastTake` は、踏み切りの前の立ちが `|v| ≥ A` で終わるときだけ求め、踏み切りの終わりには `SlowZ`（`SlowAt` か、速さ 0）だけを求めます。立ちが速さ 0 で終わる場合は、踏み切りのフレームの歩きで証明します（`RoomRun.air_frameZ`）。
* `sideStep` と `topStep` は、かたまりの左の列から左へ `16·top`（最高速の 1 フレーム、2.5 px）以内か、それより右で始まるフレームでだけ求めます。もっと左で始まるフレームは、1 フレームの移動の上限で列より左で終わります（`RoomRun.move_top_of`）。

なくなるフィールドも、加わるフィールドもありません。3 つともせまくなりました。部屋のチェックに ROM のチェックを 1 つ加えます: `Checks.fricZ`（`FrameModel.fricZeroCheck`）。

## ことば

* `vE(n)`: 部屋のフレーム `n` の終わりの垂直の状態（高さ `y`、状態 `st`: 0 は立つ、1 はジャンプ、2 は落下）。`fe(n)`: フレーム `n` の終わりの機械。`fm(n)`: フレーム `n + 1` が始まる機械。
* `v(M)`: 機械 `M` の横の速さ（符号つきのバイト）。`s(M)`: 覚えている速さ（`Player_XSpeedAbsolute`）。`ab(n)`: フレーム `n + 1` がプレイヤーのルーチンで読む覚えている速さ。
* `A`: 空中のしきい値。空中で `X_Physics` は覚えている速さから速さの上限を決めます: `A` より下なら上限は `±(A − 1)`、`A` から上ならもっと大きい。`top`: 最高速（`16·top` = 1 フレーム 2.5 px）。`16·(A − 1)` = 1 フレーム 1.5 px。
* `SlowAt(M)`: `s(M) + 1 ≤ A ∧ |v(M)| + 1 ≤ A`。
* `SlowZ(M)`: `SlowAt(M) ∨ v(M) = 0`（新しい定義 `RoomJoin.SlowZ`）。
* `jump(n + 1)`: フレーム `n + 1` がプレイヤーのルーチンで A の新しい押しを読む。`org(s)`: ジャンプの起点。`slowOf` = {112 px, 144 px}。
* `P(n)`: フレーム `n` の終わりの位置。`blockP` = 64 px: かたまりの左の列。`Low(s)`: かたまりの上面より上の空中でも、上面の高さの立ちでもない。`hi(n)`: `fm(n)` の垂直のページが 1。`y_F` = 176 px（床）。
* `W = C + goalF + aboveF = C + 111`。

## フィールド

前（ラウンド 48）:

```
(b) sideStep :  C ≤ n ∧ n + 1 < t0 ∧ n < W ∧ hi(n) ∧ hi(n + 1) ∧ y(vE n) ≤ y_F ∧ y(vE(n + 1)) ≤ y_F
                  ∧ Low(vE n) ∧ P(n) < blockP ∧ Low(vE(n + 1))                                        →  P(n + 1) < blockP
(c) topStep  :  C ≤ n ∧ n + 1 < t0 ∧ n < W ∧ hi(n) ∧ hi(n + 1) ∧ y(vE n) ≤ y_F ∧ y(vE(n + 1)) ≤ y_F
                  ∧ ¬Low(vE n) ∧ Low(vE(n + 1))                                                      →  P(n + 1) < blockP
(f) fastTake :  C ≤ n ∧ n + 1 < t0 ∧ n < W ∧ st(vE n) = 0 ∧ jump(n + 1) ∧ org(vE(n + 1)) ∉ {y_F, y_top}
                  ∧ org(vE(n + 1)) ∈ slowOf ∧ A ≤ ab(n)                                              →  SlowAt(fe(n + 1))
```

今（ラウンド 49）:

```
(b) sideStep :  … ∧ Low(vE n) ∧ P(n) < blockP ∧ blockP ≤ P(n) + 16·top ∧ Low(vE(n + 1))  →  P(n + 1) < blockP
(c) topStep  :  … ∧ ¬Low(vE n) ∧ blockP ≤ P(n) + 16·top ∧ Low(vE(n + 1))                  →  P(n + 1) < blockP
(f) fastTake :  … ∧ A ≤ ab(n) ∧ A ≤ |v(fe n)|                                              →  SlowZ(fe(n + 1))
```

どのフィールドも前提が 1 つふえ、`fastTake` は結論が弱くなりました（`SlowAt` から `SlowZ` が出ます）。だからどれも前より少なく求めます。

## なぜ `SlowAt` でなく `SlowZ` か

`t0` より前の立ちの終わりでは、覚えている速さは `|v|` か、速さが 0 です（`RoomRun.absOr0`）。`s ≥ A` を読む踏み切りは、次のどちらかの立ちから来ます。

* `s = |v| ≥ A`: 立ちは `|v| ≥ A` で終わる。`fastTake` がまだ求める場合です。
* `v = 0` で古い `s ≥ A`: 横が彼を止めた（当たりのルーチンは `v` を 0 にし、`s` はそのまま）。この場合は今は証明されています。

2 つ目の場合、踏み切りのフレームは次のように進みます（`FrameModel.modelOK` の歩きと新しいチェック）。

* 左か右があるとき、`X_Physics` は ROM の表の要素である上限と加算値を置き（`frameCaseOK` の歩き、覚えている速さは自由: `capsGood`）、`ImposeFriction` は `v = 0` からそのようなどの上限でも `|v| ≤ A − 1` で終わり、`|v|` を覚えます（チェック `fricZeroCheck`）。だからフレームは `SlowAt` で終わります。
* 左も右もないとき、移動の終わりまで速さも覚えている速さも書かれず（`caseOK` の歩き）、そのあとどのステップも覚えている速さを書きません（`InRoom.absAfter`）。だからフレームは `v = 0` と古い `s ≥ A` で終わります。`SlowAt` では終わりません。

だから左も右もないそのような踏み切りでは、ラウンド 48 の結論 `SlowAt(fe(n + 1))` は出ません。これらの歩きによれば、そこでは偽になります。そのような踏み切りのある本物の走りは知られていません: 測った 112 px か 144 px からの踏み切りで `s ≥ A` を読むものはありません。`SlowZ` は歩きが与えるもので、これで足ります: `SlowZ` からの空中のフレームは右へ高々 `16·(A − 1)` しか動かさず、`SlowZ` で終わります（`RoomRun.air_frameI`）。

## 証明したこと

* `FrameModel.fricZeroCheck`（新しい ROM のチェック、部屋のチェックのフィールド `Checks.fricZ`）: ROM の表のどの右の上限と左の上限、どの端数、加算値、向き、当たりのビットの下 2 ビットのどの値でも、`ImposeFriction` は `v = 0` から `|v| ≤ A − 1` で終わり、覚えている速さは `|v|`。
* `FrameModel.fric_zero`、`air_c4Z`、`air_pathAZ`、`air_pathBZ`（ファイル `Theorems/TakeZero.lean`）: プレイヤーのルーチンから空中で（または始まるジャンプで）`v = 0` と任意の覚えている速さから、フレームは移動の終わりに `|v| ≤ A − 1`、移動 `16·v`、覚えている速さは `A − 1` 以下か `v = 0` で来ます。
* `RoomRun.air_frameZ`: 入る前の部屋のフレームで、空中（または踏み切り）で `v = 0` から始まり、移動の終わりのあと `CollideP` なものは、右へ高々 `16·(A − 1)`、左へ高々 `16·(A − 1) + 256` 動かし、`SlowZ` で終わります。
* `RoomRun.air_frameI`（`SlowZ` から: `air_frame` か `air_frameZ`）、`slowZ_fm`、`slow_nextZ`、`slow_keepZ`: `SlowZ` はジャンプのあいだ続きます。
* `RoomRun.slowJump_of`（文は同じ）:

```
t0 < W  ∧  C ≤ n  ∧  n + 1 < t0  ∧  st(vE n) = 1  ∧  org(vE n) ∉ {y_F, y_top}  ∧  org(vE n) ∈ slowOf   →   P(n + 1) ≤ P(n) + 16·(A − 1)
```

  踏み切り `T` にもどります（`jump_back`）。`ab(T) < A` なら前と同じく `SlowAt`（`slow_take`、`slow_next`）。`ab(T) ≥ A` なら、`T` での `absOr0` から `v(fe T) = 0`（このとき `slow_nextZ`、歩き）か `s(fe T) = |v(fe T)|` で、後者なら `|v(fe T)| ≥ A` でフィールド `fastTake` が `SlowZ` を与えます。それから `slow_keepZ` と `air_frameI`。
* `RoomRun.offTop_of_steps`（文は同じ）: `P(n) + 16·top < blockP` のフレームの (b) と (c) は `move_top_of`（`P(n + 1) ≤ P(n) + 16·top`）から、ほかはフィールドから。
* 循環はありません: `move_top_of`、`absOr0`、`air_frame` と歩きは、`sideStep`、`topStep`、`fastTake`、`slowJump_of` のどれも使いません。

## 測ったこと

`take-zero-check`（ネイティブのプログラム、`Main.takeZeroCheck`）: `fricZeroCheck` は真です。`capsGood` が許す上限は、右へは 1 フレーム 2.5、1.5、1、0.75 px、左へは 1 フレーム 2.5、1.5、1 px で、加算値は 6 つです。すべての場合で、`ImposeFriction` は速さ 0 から `|v|` が 1 フレーム 0.125 px 以下で終わり、`A − 1`（1 フレーム 1.5 px）より下です。

`room-top-force R yC all rows`（測るだけ、`Main.roomTopForce`）は、`room-top-rows`（ページ [c-7-8-14](c-7-8-14-TakeRows-ja.md)）と同じようにチェック `topRun` の閉包を作ります。違いは 1 つです: `all` の高さからのジャンプはどの落下の力でも遅く、`rows` の高さからのジャンプは落下の力が `OffDrop.slowF`（`A` より下の踏み切りの落下の力）のどれかのときだけ遅い。そのような変種が成り立てば、チェック `slowAbsR`（`slowAbsRow_spec`: `slowF` の落下の力をもつ整った段からの踏み切りは `A` より下の覚えている速さを読んだ）が、フィールドなしで遅さの上限を与えます。112 px から 176 px までの整った段のどれからも、`A` より下の踏み切りの落下の力は 2 つ、`A` から上の踏み切りの落下の力は 1 つで、それは `slowF` のどれでもありません。

| 遅いジャンプ | 組 | 上限に反する組 | 最大の上限 | 結果 |
|---|---|---|---|---|
| 112 px と 144 px から、どの落下の力でも（`room-top-rows 7 16 7,9`） | 171,400 | 0 | 169 px | 真 |
| 112 px と 144 px から、`slowF` の落下の力のときだけ | 171,400 | 446 | 216.5 px | 偽 |
| 112 px からはどの落下の力でも、144 px からは `slowF` の落下の力のときだけ | 171,400 | 68 | 189 px | 偽 |
| 144 px からはどの落下の力でも、112 px からは `slowF` の落下の力のときだけ | 171,400 | 378 | 216.5 px | 偽 |

上限は `goalP` = 173 px 以下でなければなりません。表の 2 行目では上限に反する最初の組は 112 px からのジャンプ、3 行目では 144 px からのジャンプで、どちらも落下の力は `slowF` のどれでもありません。だからどちらの高さでも、チェックは落下の力が `A` より下の踏み切りのものでないジャンプにも遅さの上限を要し、落下の力はどちらの高さでも `fastTake` の代わりになりません。

## 本物の走り

どれも最後の Lean の編集のバイナリ（md5 a82f7505）で、ネイティブに、`leanman exec` で 4 つずつ走らせました。どれも終了コード 0 です。FM2 は動画で、測るのにだけ使います。

* `take-zero-check`: 「測ったこと」のとおり（`fricZeroCheck` は真）。
* `room-top-band`: `topRunB` は真（447 s。チェックはラウンド 48 から変わりません）。閉包は 171,400 組。上面より上で限りに反するものは 0。いちばん大きい限りは 169 px。垂直のページ 1 でない次のフレームは 0。`RoomLand` の着地のチェックは真。
* `room-top-rows 7 16 7,9`: 同じ閉包で、`okC` と `floorOKP` に反する組は 0。
* `room-early FM2 3000`: `t0 < W` の走りが 1235。`sideStep`、`topStep`、`floorLand`、`standLow`（`C + 67` より前）、`highLeft`、`slowJump`、`fastTake` に反するフレームは 0（床でも上面でもない立ちからの、`s ≥ A` を読む踏み切りは 0）。
* `room-wall-top FM2 3000 700`: 走り 3000。`W` より前に限らずすべてのフレームで、`t0` より前の床でも上面でもない立ちは 127（0、64、80、96、112、144、160 px）。そこからの踏み切りは 99 で、`s ≥ A` を読むものは 0。そのような立ちの終わりの符号つきの速さ `v` はいちばん大きくて右へ 1 フレーム 0.375 px（プログラムは左への `|v|` を出しません）。`W` より前のフレームで、`floorLand`、`standLow`（`C + 67` より前）、`highLeft`、`slowJump`、`fastTake`、`farNear` に反するものは 0。`sideStep` と `topStep` に反するものも 0。
* `room-high-search FM2 111 3 150`: 高い立ち 298、そのうち `W` より前が 260、最初は `C + 98`、どれも x 16 px より左。`standLow`（`C + 67` より前）、`highLeft`、`floorLand`、`farNear` に反するものは 0。`W` より前で垂直のページ 1 でないフレームは 0。
* `room-off-stand`: `keepOK` は真。`route-check FM2`: 終了コード 0。

これらのプログラムは `sideStep`、`topStep`、`fastTake` をラウンド 48 かそれより前の形で数えます。その形はラウンド 49 のフィールドより多く求めるので、それに反するものが 0 なら、新しいフィールドに反するものも 0 です。前の `fastTake` の前提をみたす測った踏み切りはないので、新しい前提をみたすものもありません。

## 残っていること（証明していない）

* `fastTake`: `|v| ≥ A` で終わる立ちからの、112 px か 144 px からの踏み切り。前提を満たす測ったフレームはありません。証明には、そのような立ち（左の壁の上か、かたまりの左の横）での当たりのルーチンが要ります。ジャンプの落下の力はこのフィールドの代わりになりません（「測ったこと」: どちらの高さからのジャンプも遅い踏み切りの落下の力のときだけ遅いとすると、チェック `topRun` は成り立ちません）。
* `sideStep`、`topStep`: かたまりの左の列から左へ 2.5 px 以内で始まるフレーム（`topStep` ではその右も）。かたまりのマスを知る当たりのルーチンの歩きが要ります: `RoomCorner` の歩きがおおうのは、床のフレームと床からのジャンプの上がるフレームだけです。
* `C + 67` より前の `standLow`、`highLand`、`farNear`: 変わりません。
