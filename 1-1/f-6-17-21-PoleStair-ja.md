[← Back](README-ja.md) | [English](f-6-17-21-PoleStair.md) | [Japanese](f-6-17-21-PoleStair-ja.md)

# 階段が行の表を読むとき

37 回目のラウンド（[ブロックのオブジェクトのオフセットを知って、頭が当たるとき](f-6-17-20-PoleOffset-ja.md)）は、フィールド `ctlKeep`（添え字やポインタを通す書き込みは画面のバッファの制御バイト `ctl` を書かない。触るフレームより前のフレーム）を、3 つの場所で求めました:

* 城の行のループ。
* `RenderUnderPart` の書き込み。`RenderUnderPart` は、1 つのメタタイルの列を行 `X` から下へ描くルーチンです。
* 頭が当たるときの 2 つの書き込み。`InvS`（ブロックのオブジェクトのオフセットが 0 か 1）で始まらないフレームで。

このラウンドは、あとの 2 つでこのフィールドを証明します。`ctlKeep` は城のループでだけ求めます。`RenderUnderPart` での証明には、1 命令の新しいフィールド `stairRow` が要ります。

## `InvS` でないフレームでの、頭が当たるとき

触るフレームまでの各フレームは `InvS` で始まります（`PoleOffset.invS_frames`。フィールド `keepB`、`bufAll` と操作のときの事実から）。37 回目は、`Run.ctlR` が操作のときの事実を持たなかったので、それを使いませんでした。いまは `Run.ctlR` がそれをとります:

* `hcY : PoleTileKeep.keepCheckOfY sy m0 = true`（2 つのバイトとともにフレームを歩くチェック）。
* `hwb : FrameKeep.Watched (PoleTileKeep.watchB sy m0) (R.seq 0)`（操作のときの 2 つのバイト）。
* `hmap : PoleTileWalk.ColMap (PoleFrame.spotsF sy m0) (R.seq 0)`（操作のときの地図）。

なので `InvS` でない場合は起きず、このページの歩き（オフセットを知る）がどのフレームでも走ります。

## 歩きが `RenderUnderPart` で失敗したわけ

階段のオブジェクトは、階段の各列を `RenderUnderPart` で描きます。始めの行 `X` は表から、段のカウンタ（`StaircaseControl`）の添え字 `Y` で読みます:

```
カウンタ := カウンタ − 1;   Y := カウンタ;   X := 行の表[Y];   … RenderUnderPart
```

最初の列では、下げる前にカウンタを始めの値 `top`（階段の `LDA #` のオペランド）にします。カウンタはフレームをまたいで残るので、フレームの歩きはそれを知りません。歩きは `Y` を 256 個の値全部に分け、そのうちの 1 つ（表の終わりよりずっと先の添え字）で読むバイトは、`RenderUnderPart` の書き込みが `ctl` になる行を与えます。

## 言葉

* `rd`（`PoleStair.rd`）: 階段が行の表を読むところ。階段のオブジェクトの最初の `LDX abs,Y`（新しいシンボル `StaircaseObject`）。
* `top`（`PoleStair.top`）: カウンタの始めの値。階段のオブジェクトの最初の `LDA #` のオペランド。
* `StairRow(m)`（`PoleStair.StairRow`）: `pc(m) = rd → Y(m) < top`。1 命令の条件です: 階段は表の中を読む。
* `ResidC(m)`（`PoleStair.ResidC`）: 城の行のループ（`CRendLoop` から `ChkCFloor` まで）。`PoleOffset.ResidC` の 2 つの場所の 1 つです。

## 歩き（`Theorems/PoleStair.lean`）

37 回目の歩き（フレームの始まりでオフセットを知る。`PoleOffset.startO`、`guardO`）に 2 つの変更をしたものです:

* 分け方 `spS`: `rd` で、`Y` を `top` より小さい値に分けます。`StairRow` を満たすどの機械も覆います（`cov_spS`。パート e の、条件つきの `SideAcross.CovH`）。ほかでは前と同じ `SideLoop.spL` です。
* テスト `okS`: 解析の書き込み以外の、添え字やポインタを通す各書き込みで、その書き込みが `ctl` を外す（`PoleNear.missT`）か、城のループにあること。`RenderUnderPart` の書き込みは、もう通しません。

ROM では、探索に失敗はなく、表は 63,946 状態です。探索は 12 秒、チェック `PoleStair.sCheck` はネイティブで 15 秒かかります（`pole-keep stair-check`）。

## 証明すること

`stair_frame`: 操作中のフレーム `m` で、`InvS(m)` で始まり、その命令が `guardE` の `CleanK`、`KeepB`、`StairRow` を満たすもの。各 `k` で:

```
(∀ j < k, ¬CtlStore(trace(m, j)))  ∧  frame(trace(m, k)) = frame(m)  ∧  pc(trace(m, k)) ≠ store  ∧  ¬ResidC(trace(m, k))
    →  NoW(ctl, trace(m, k))
```

`stair_frames`: `InvS` で始まり、命令が `StairRow` を満たす各フレーム `n < ix g` で同じこと。

`PoleJoin.Run.ctlR`: `n + 1 < ix g` の各フレーム `n` で、フレームの各命令で `CtlR`:

* 解析の書き込みでは `PoleBcol.frames_bcol` から。
* 城のループでは `ctlKeep` から。
* ほかは `stair_frames` から。`InvS` は `invS_frames` から、`StairRow` はフィールド `stairRow` から。

## フィールド

狭めたもの（前より求めることが少ない）:

```
ctlKeep :  ∀ n, n + 1 < ix g → ∀ k,  ResidC(trace(all n, k))  →  CtlR(trace(all n, k))
```

37 回目は `(PoleOffset.ResidC(trace(all n, k)) ∨ (¬InvS(all n) ∧ PoleNear.ResidC(trace(all n, k)))) → CtlR(trace(all n, k))` を求めました。

新しいもの（1 命令）:

```
stairRow :  ∀ n, n + 1 < ix g → ∀ k,  StairRow(trace(all n, k))
```

`stairRow` は、前の `ctlKeep` の `RenderUnderPart` での部分より弱くはありません。階段が表の外を、`ctl` の行を与えない添え字で読む走りでは、前のフィールドはそこで成り立ち、`stairRow` は成り立ちません。そのような走りは測っていません。

## カウンタの不変条件にしなかったわけ

操作のときのカウンタの範囲と、それを保つフレームがあれば `stairRow` になります。でも、カウンタだけの範囲で、どのフレームも保つものはありません。0 では、階段の 1 列で 255 になり、次は 254、… となります。それが起きるかどうかは、エリアのデータの各階段の長さによります: 表より長くない階段では、カウンタは 0 以上で終わります。1 つのフレームの歩きは、エリアのデータのどのオブジェクトを描くかを知りません。そのような証明には、エリアのデータの事実が要ります: そのポインタと、地上のフレームをまたいで残る解析のオフセットです。

## シグネチャ

* `PoleJoin.Run.ctlR` と `PoleJoin.Run.ctl6` は、`hIB` のあとに `(hcY) (hwb) (hmap)`（上の型）をとります。
* `PoleParserRun.invJ_run`、`inv_run`、`colMono_run`、`colEdge_run`、`tilesCol_run` は、`hIB` のあとに `(hcY) (hwb) (hmap)` をとります。`tilesCol_route` は `htop` のあとに、`R.pole.seq 0` でそれらをとります。
* 非公開の `route_1_1` は、`PoleTileKeep.keepY_of_Z pole_check_z` と、操作のときの地図と 2 つのバイト（`PoleTileCtl.colMap₀`、`PoleTileCtl.watch₀`。前から持っていた）を渡します。結論は今も `1748 + j ≤ L` です。
* `PoleNear.nCheck` は、このページのチェックと [`PoleUncut`](f-6-17-22-PoleUncut-ja.md) のチェックになり、`PoleUncut` で定義します。`PoleOffset.oCheck` はその一部ではありません。

## 測ったこと

`pole-keep parser FM2 96`（TAS、900 から 1089 からのランダムな走り、最初の操作からのランダムな走り。操作中に始まるフレーム）:

| | TAS | ランダム 900–1089 | 最初の操作からのランダム |
|---|---|---|---|
| 操作中に始まるフレーム | 719 | 14,318 | 25,980 |
| 階段が表を読む回数、地上 | 6 | 56 | 0 |
| そのうち `StairRow` が偽のもの | 0 | 0 | 0 |
| 読んだ添え字 | 0 から 5 | 0 から 4 | なし |
| 1 フレームで読む最大の回数 | 1 | 1 | 0 |
| 階段が下げるときにカウンタが 0 | 0 | 0 | 0 |
| 地上のフレームの始まりのカウンタ | 0 から 6 | 0 から 5 | 0 |
| `RenderUnderPart` の書き込み、そこでの最大の行 | 77、12 | 548、10 | 170、10 |
| 37 回目の `ctlKeep` を求めた命令 | 352 | 3,738 | 170 |
| 狭めた `ctlKeep` を求める命令 | 275 | 3,190 | 0 |
| そのうちそれが偽のもの | 0 | 0 | 0 |

## 証明していないこと

* 城の行のループでの `ctlKeep`: ループは城のオブジェクトのデータがくれる行から始まります。41 回目: 証明し、フィールドはなくなりました（[城の行のループは画面のバッファの制御バイトを書かない](f-6-17-24-PoleCastle-ja.md)）。
* `stairRow`: エリアのデータの階段の長さが要ります。

**ファイル。** `Theorems/PoleStair.lean`（新しい）。`Theorems/PoleOffset.lean`（`PoleNear.nCheck` の定義を外へ移した）。`Theorems/PoleJoin.lean`（`ctlKeep`、`stairRow`、`Run.ctlR`、`Run.ctl6`）。`Theorems/PoleParserRun.lean`（3 つの仮定）。`Smbrta/Syms.lean`、`tools/smb-symbols.txt`（シンボル `StaircaseObject`）。`Main.lean`（非公開のルートが 3 つの事実を渡す、`pole-keep stair-check`、`stair-search`、`stair-try`、`pole-keep parser` の数）。
