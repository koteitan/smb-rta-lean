[← Back](README-ja.md) | [English](f-6-17-24-PoleCastle.md) | [Japanese](f-6-17-24-PoleCastle-ja.md)

# 城の行のループは画面のバッファの制御バイトを書かない

38 回目のラウンドから、フィールド `ctlKeep` は、城の行のループ（`PoleStair.ResidC`: `CRendLoop` から `ChkCFloor` まで）でだけ、1 つのことを求めました。触るフレームより前の各フレームで、添え字やポインタを通す書き込みは画面のバッファの制御バイトを書かない（`PoleCoin.CtlR`。[階段が行の表を読むとき](f-6-17-21-PoleStair-ja.md)）。このループは、城の 1 つの列の行を、始めの行から行 10 まで、メタタイルのバッファに書きます。始めの行が 11 以上だと、ループはページ全体を回り、書き込みの 1 つが制御バイトになります。

パート e は、触る前の数えるフレームのそれぞれで、スクロールの処理を呼んだところから、ループの頭で始めの行が 10 以下であること（`SideAcross.CastleRow`）を証明します（[エリアの解析のポインタとオフセットはフレームをまたいで保たれる](e-2-10-3-29-AreaInv-ja.md)、`SurfaceFrames.OnFrames.frameInv`、`OnFrames.castleRowAt`）。このラウンドは、その行を `ctlKeep` に使います。フィールドはなくなります。

## 言葉

```
m            = フレームの始めの機械、i はその入力、trace(k) はその k 番目の命令
ResidC(x)    := CRendLoop ≤ pc(x) < ChkCFloor                         （城の行のループ）
NoW_c(x)     := x の命令の書き込み先 t で t < 0x2000 かつ t mod 2048 = c のものはない   （c: 制御バイト）
CtlR(x)      := （PoleKeepFar.farStore が片づける書き込みでない）→ NoW_c(x)
CastleRow(x) := pc(x) = CRendLoop → X(x) ≤ 10                          （パート e の SideAcross.CastleRow）
arrAt        := プレイヤーのルーチンに来る最初の命令（CtrlKeep.arrAt）
RowAt(m, i)  := (∃ n₀, pc(trace n₀) = PlayerCtrlRoutine ∧ frame(trace n₀) = frame(m))
                → ∀ k n, arrAt ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(m) → CastleRow(trace n)
```

## 主張

`PoleCastle.ctl_frame`。`m` から始まるフレームで、操作中に始まり（`FrameKeep.StartK`）、命令が `FrameKeep.guardE` の `CleanK` を満たし、ルーチン、モード、タスクをアドレスで書かず、エリアの値 `AreaOK v` と `SideAcross.FactsAt` で始まり、`RowAt(m, i)` を満たすもの:

```
∀ k,  frame(trace k) = frame(m)  →  ResidC(trace k)  →  NoW_c(trace k)
```

`PoleCastle.castle_all`。パート e の `OnFrames` と `AreaRun` のフレームで、触るフレームより前の各フレームは、数えるものも数えないものも、その行を持つ:

```
∀ n,  n + 1 < ix g  →  RowAt(all n, inp n)
```

ROM のチェックは `PoleCastle.xCheck sy m0 v` と、パート e の `SideAcross.check sy m0 v`（`AreaRun` の中）です。新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。

## 証明

`ctl_frame` には 3 つの歩きがあります:

1. **プレイヤーのルーチンまで**（`preCheck` の 1 つめの歩き）。フレームの始めから `SubsOnce` の歩きをし、各状態でテストをします（`walkT`、`run_T`）: `pc` は城のループの中になく、スクロールの処理を呼ぶところにもない（`tpA`）。表は、ルーチンまでの専用の探索です（`s0Search`）。だから、ルーチンに最初に来る前には、ループの中の命令も、スクロールの処理を呼ぶ命令もありません。ルーチンに来ないフレームには、ループの中の命令がまったくありません。
2. **スクロールの処理を呼ぶところまで**（`preCheck` の 2 つめの歩き）。同じ歩きを `SubsOnce` の表でし、`PlayerSubs` に最初に来るまで、テスト「城のループの中にない」（`tpS`）をします。だから、スクロールの処理を最初に呼ぶ前には、ループの中の命令はありません。
3. **スクロールの処理を呼んでからフレームの終わりまで**（`castleCheck`、`castle_frameX`）。パート e の `SideAcross.near_sideA` の歩き（その表と、ループの頭で `CastleRow` により `X` を 0 から 10 の値に分けること）に、テスト `okX` を加えます: 城のループの中では、書き込み先は制御バイトを外れる（`PoleNear.missT`）。ループの書き込みは、メタタイルのバッファのアドレスに行を足すので、行が 10 以下ならテストは成り立ちます。

`castle_all` は、各フレーム `n` を 2 つの数えるフレームのあいだに置きます（`locate`: `ix(j − 1) ≤ n < ix j`）:

* `n + 1 < ix j` なら、そのフレームは数えないフレームで、プレイヤーのルーチンに来ません（`OnFrames.lagNo`）。だから `RowAt` は、示すことなしに成り立ちます。
* `n + 1 = ix j` なら、それは数えるフレーム `j < g` です。`AreaInv.Inv` で始まるので（`OnFrames.invAll`、`OnFrames.invLag`）、パート e の歩きが、スクロールの処理を呼んだところから行を与えます（`OnFrames.frameInv`）。フレームは、ルーチンに来たあと、その呼び出しに 1 度だけ来ます（`GuardE.subs_onceE`）。これは `OnFrames.castleRowAt` の証明です。`castleRowAt` には、使わない前提が 1 つ多くあります。

`PoleJoin.Run.ctlR`: フレーム `n` の城のループの命令では、`ctl_frame` と `castle_all` で。

## フィールド

なくしたもの:

```
ctlKeep : ∀ n, n + 1 < ix g → ∀ k, ResidC(tr k) → CtlR(tr k)
```

新しいフィールドはありません。`stairRow` は変えません（全体の形 `PoleStair.StairRow` のまま）: パート e の `AreaRun.stair` がそれを使います。

シグネチャ:

* `PoleJoin.Run.ctlR` と `PoleJoin.Run.ctl6` は、`hmap` のあとに `(hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (Ar : SurfaceFrames.AreaRun sy m0 R.keep.toFrames v) (hcX : PoleCastle.xCheck sy m0 v = true)` をとります。
* `PoleParserRun.invJ_run`、`inv_run`、`colMono_run`、`colEdge_run` は `hmap` のあとに、`tilesCol_run` と `tilesCol_route` は `hcF` のあとに、`(hcX : PoleCastle.xCheck sy m0 v = true)` をとります。`hck` と `Ar` は `Nm.ctrl` と自分の `AreaRun` から渡します。
* `route_1_1` と `PoleJoin.Run.bNoW`: 変わりません。
* 新しい非公開の証明: `Proof.PoleCastle.pole_castle_check : PoleCastle.xCheck sy ctx 1 = true`。

循環はありません: `AreaRun` は、`OnFrames.areaRun` から、`SideAcross.FactsAt`（`bNoW`、`bKeep`、`keepB`、`bufAll` から）と `stairRow` で作ります。`Run.ctlR` は使いません。

## 測ったこと

ROM の上で（ネイティブ、エリアの種類 1）:

| チェック | 結果 | 時間、メモリ |
|---|---|---|
| プレイヤーのルーチンまでの歩き（239 状態）とスクロールの処理を呼ぶところまでの歩き（378 状態）、`pole-keep castle pre` | どちらも真 | 0.08 秒 |
| テスト `okX` をつけた城の歩きの探索（`SideAcross` の表）、`pole-keep castle search` | 失敗 0、キー 53,298 | 13 秒、0.43 GB |
| `xCheck`、`pole-keep castle check` | 真 | 13.9 秒、0.51 GB |
| 全体の `prove.py` での非公開の `Proof.PoleCastle` | ビルドした | 23 秒 |

40 回目の同じループの歩き（`AreaCastle` の表の上、マージされていない）は、キー 141,699 で、28 秒から 41 秒かかりました。

`pole-keep parser FM2 96`（終了コード 0。操作中に始まるフレーム）:

| | TAS | ランダム 900–1089 | 最初の操作からのランダム |
|---|---|---|---|
| 操作中に始まるフレーム | 719 | 14,318 | 25,980 |
| 城の行のループの命令（`ctlKeep` を求めていたところ） | 275 | 3,190 | 0 |
| そのうち `CtlR` が偽のもの | 0 | 0 | 0 |

ブリーフのほかのチェック（`pole-frame-check`、`pole-rule-check`、`pole-read-check`、`pole-height-check`、`pole-far-check`、`pole-keep check`、`search`、`ctl`、`coin`、`bcol`、`near-check`、`offset-check`、`stair-check`、`uncut-check`、`floor check`、`floor q0`、`floor r-once`、`castle pre`、`castle search`、`castle check`、映画とフレーム 1089 からの `route-check`）も同じバイナリで走らせ、終了コード 0 で終わりました。ガードは変えていないので、`keep-frames-check` と `up-clean-u` は走らせていません。

## 証明していないこと

* `stairRow`（階段は行の表を表の中で読む）: フレームをまたぐ事実が要ります（[階段が行の表を読むとき](f-6-17-21-PoleStair-ja.md)）。
* `PoleNear.ResidB` の書き込みでの `bKeep`、`coinBuf`、`readC`、`bufAll`、`keepB`: 変わりません。

**ファイル。** `Theorems/PoleCastle.lean`（新しい）、`Theorems/PoleJoin.lean`（`ctlKeep` をなくした、`Run.ctlR`、`Run.ctl6`）、`Theorems/PoleParserRun.lean`（上の 6 つの定理）、`Main.lean`（`genPoleCastle`、経路の `tilesCol_route` の呼び出し、`pole-keep castle`）。
