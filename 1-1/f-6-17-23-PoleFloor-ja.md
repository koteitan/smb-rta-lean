[← Back](README-ja.md) | [English](f-6-17-23-PoleFloor.md) | [Japanese](f-6-17-23-PoleFloor-ja.md)

# 触るフレームで、スクロールの処理のあとの床

38 回目のラウンドまで、フィールド `tilesCol` は、触るフレームで、マリオのページが旗のページの 2 つ以上前のときの横の判定の読みの直後に、旗の列で、フレームの始めのエリアの解析の列がまだ旗の列まで来ていないことを求めました（`PoleSlot.TileSlotC`、[エリアの解析の場所](f-6-17-14-PoleSlot-ja.md)）。このラウンドはそれを証明します。フィールドはなくなり、足したフィールドはありません。

## フィールドがあったわけ

触るフレームの歩き（[触るときの旗のタイル](f-6-17-14-PoleSlot-ja.md)）は、触るには位置が旗の範囲にあることがいる、と示します: 動きの終わりでマリオが範囲より左だとして、ルーチンのバイトが旗のものにならないことを示します。旗から遠いところでは、横の判定がどこを読むかを知りませんでした。だから、ページが旗の 2 つ以上前で旗の列の読みでは、解析がまだ旗の列を描いていないのでなければ、旗のタイルを除けませんでした。

## 2 つの場合

触るフレームの始めの解析の列を `c₀`（1 ページに 16）、旗の列を `colP = 16·pg + col`、フレームの始めの画面の左端を `e₀`（px）と書きます。

* `c₀ < colP`: これは `TileSlotC` の結論なので、`TileSlotC` はどの命令でも成り立ちます。33 回目の歩きが範囲を与えます。
* `colP ≤ c₀`: 解析の不変式（`16·c₀ ≤ e₀ + 384`、[ルートのフレームでのエリアの解析](f-6-17-10-PoleParserRun-ja.md)）から `e₀ ≥ lo` で、床は `lo = 16·colP − 384` です。スクロールの処理の終わりの押し戻しはマリオを左端かその右に置き、左端は戻りません。だから、スクロールの処理を呼んだすぐあとで、マリオの画素は `lo` 以上です（`floor_at`）。触るフレームの新しい歩きはその床から始まり、旗から遠い読みについて何も求めません。

## 本物のフレームでの床（`floor_at`）

操作中のフレーム `m` で、プレイヤーのルーチンとスクロールの処理 `Q` に来るもの。始めに右端が左端の 255 px 右（mod 2¹⁶）で、`left16(m) + 384 < 65280` とします。すると、スクロールの処理を呼んだ次の命令にあるフレームの各命令 `j` で:

```
left16(m)  ≤  pixel16(trace(m, j))
```

証明:

* フレームは、始めから `Q` まで端のバイトを保ちます（`keep_q0`: `EdgeStep.keep_q` の歩きを、ルーチン、モード、タスクの書き込みで切らないもの。触るフレームには `Q` のあとにそのような書き込みがあります）。
* スクロールの部分は右端の関係を保ちます（`RightEdge.scroll_rel`）。画面の外のビットのルーチンと押し戻しは、マリオを左端か、その右 255 px 以内に置きます（`ClampSide.clamp_end`、`ClampSide.left_of`）。戻りは RAM を保ちます（`SurfaceFrames.ret_step`）。
* 呼び出し全体は左端を保つか、`Y ≤ X` だけ右に動かします（`ScrollRule.scroll_call`）。
* どちらの道も呼んだ次の命令に来て、フレームはそこに 1 度だけ来ます（`r_once`: `SubsOnce` の 2 つの歩きを、スクロールの処理のかわりにその命令でしたもの）。だからその命令で、マリオの画素はそこの左端以上で、その左端は `e₀` 以上です。

`PoleParserRun.floor_run` は、これをルートの触るフレームに置きます: フレームは右端の関係（`OnFrames.relAll`、`OnFrames.edgeLag`）と、64,896 px より下の端（`OnFrames.readAllB` と ROM の数）で始まります。`colP ≤ c₀` と解析の不変式とで、そこで `lo ≤ px` になります（`PoleFloor.FloorAt`）。

## 床の歩き（`PoleFloor.floorCheck`）

25 回目の歩き（`PoleTileKeep.walkZ`）に、次の変更をしたものです:

* スクロールの処理を呼んだすぐあとで、位置を `lo` からの位置の部分と合わせます（`floorSplit`: `lo` のページでは `lo` の画素からの画素をいくつかの部分に、またはもっとあとのページ）。
* 押し出し（`ImpedePlayerMove`）の画素への足し算で、画素を値に分けます。だから押し出しはページを知ったままにします。
* ページが旗の 2 つ前までのとき、横の判定の画素の足し算で画素を値に分けます。読みのすぐあとで、それを含む床の部分に戻します（状態の知ることは減り、それは安全です）。
* 横の判定の各読みのすぐあとのテスト（`readLow`）: ページが旗の 1 つ前まで、と知っているか、2 つ前まで、と知っていて、読みの場所を知っていて、旗の列にないこと。

だから、場所を知らずに旗の 2 ページ以上前の横の判定の読みはありません: 歩きは、旗から遠い読みについて何の条件もいりません。そのような読みのすぐあとで、バイトは旗のタイルではありません。フレームの始めの地図からです（`tileRead_afterL`）。

ROM では、探索に失敗はなく、表は 738,319 状態（33 回目の歩き: 498,138）、1,590 万ステップです。探索は 109 秒、探索を含むチェックはネイティブで 164 秒、5.3 GB です（`pole-keep floor report`、`pole-keep floor check`）。読みのあとも画素の値を持ち続けた最初の試みは 6 GB を超えて、止めました。

## 証明すること

* `no_write_frameZL`: `PoleTileKeep.no_write_frameZ` と同じで、`TileCol` のかわりに、スクロールの処理を呼んだすぐあとの床（`FloorAt`）を使うもの。
* `inRange_of_frameZL`: 床のある触るフレームでは、動きの終わりの位置が旗の範囲にある。
* `PoleJoin.Run.inRange`（シグネチャは同じ）: 上の 2 つの場合で。

ほかの新しく証明したこと: `keep_q0`、`r_once`、`floor_at`、`cov_floor`、`cov_zoneTL`、`tileRead_afterL`。

## フィールド

なくなったもの:

```
tilesCol :  ∀ n, WriteStep(fm g, n) → ∀ j ≤ n,
  pc = read + 2  →  save ∈ idx  →  page + 1 < pg  →  onCol(readAt)  →  c₀ < colP
```

足したもの: なし。

`PoleJoin.Run.TileColAll`（チェックと変化の行からの定理、`PoleParserRun.tilesCol_run`）には部分が 2 つ増えました: `colP ≤ c₀` のときの触るフレームの床（`floor_run`）と、`floorCheck` です。

シグネチャ:

* `PoleParserRun.tilesCol_run` と `tilesCol_route` は、最後に 4 つの引数を取ります: `(hsub : SubsOnce.subsCheck sy m0 = true) (hq0 : PoleFloor.qCheck0 sy m0 v = true) (hro : PoleFloor.rOnceCheck sy m0 = true) (hcF : PoleFloor.floorCheck sy m0 = true)`。
* `PoleJoin.Run.inRange` と `route_1_1`: 変わりません。

`Proof.PoleFloor` に 3 つの新しい非公開の証明があります: `pole_floor_check : floorCheck sy ctx = true`、`pole_floor_q0 : qCheck0 sy ctx 1 = true`（ネイティブで 1.5 秒）、`pole_floor_once : rOnceCheck sy ctx = true`（ネイティブで 3 秒）。

## 測ったこと

`pole-keep parser FM2 96`（操作中に始まるフレーム）:

| | TAS | ランダム 900–1089 | 最初の操作からのランダム |
|---|---|---|---|
| スクロールの処理を呼んだ次の命令に来た数 | 719 | 10,086 | 18,682 |
| 1 フレームでいちばん多く来た数 | 1 | 1 | 1 |
| いちばん小さい（そこでのマリオの画素 − フレームの始めの左端） | 23 px | 0 px | 0 px |
| そのうち 0 より下（`floor_at` が偽） | 0 | 0 | 0 |
| 解析の列が旗の列まで来たフレームで来た数 | 103 | 6,830 | 0 |
| そのうち床より下（`FloorAt` が偽） | 0 | 0 | 0 |
| マリオのページが旗の 3 つ以上前で、旗の列の横の読み | 75 | 0 | 3,376 |
| そのうち、解析の列が旗の列まで来たフレーム | 0 | 0 | 0 |
| そのようなフレームで、ページが旗の 2 つ前で旗の列の横の読み | 0 | 0 | 0 |

## 証明していないこと

* `PoleNear.ResidB` の 5 つの書き込みでの `bKeep`、`coinBuf`、`readC`、`bufAll`、`keepB`、`ctlKeep`、`stairRow`: 変わりません。
* ビルドの時間: 非公開の `Proof.PoleFloor` は、ほかの仕事のある全体の `prove.py` で 174 秒から 220 秒かかります（床の歩きのチェックを持ちます）。

**ファイル。** `Theorems/PoleFloor.lean`（新しい）。`Theorems/PoleJoin.lean`（`tilesCol` がなくなった、`Run.TileColAll`、`Run.inRange`）。`Theorems/PoleParserRun.lean`（`floor_run`、`tilesCol_run`、`tilesCol_route`）。`Main.lean`（`genPoleFloor`、ルートの `tilesCol_route` の呼び出し、`pole-keep floor report|check|q0|r-once`、`pole-keep parser` の数）。
