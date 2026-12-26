[← Back](README-ja.md) | [English](f-6-17-31-PoleEToBG.md) | [Japanese](f-6-17-31-PoleEToBG-ja.md)

# 敵の下の空のブロックは、その行が列の行でなければ、ブロックのバッファの列をはずれる

プレイヤーが下からたたいたばかりのブロックの上に敵が立つと、`HandleEToBGCollision` はブロックのバッファに空のメタタイルを書きます。敵のブロックのポインタを通して書きます（`STA (zp),Y`）。ポインタは `GetBlockBufferAddr` が作り、行 `Y` は `BlockBufferCollision` が敵の高さから作ります。46 回目のラウンドまで、フィールド `bKeep`（添字かポインタを通す書き込みはブロックのバッファの列 `B` を書かない）は、この書き込みでどのフレームでも求められていました。

いま `PoleUpd` の歩きがこの書き込みを片づけます。ただし `Y` が `B` の行のところは除きます。フィールドは増えません。ブロックのオブジェクトのオフセットが 0 か 1 で始まるフレームで、ルーチン、モード、タスクの最初の書き込みより前では、`bKeep` はこの書き込みで、`Y` が 2 つ目のブロックのバッファでの `B` の行であるところでだけ求められます。

## 言葉

```
tr_n(k)      := trace(all n, inp n, k)              フレーム n の k 番目の命令
noCtl_n(k)   := ∀ j < k, CtlStore(tr_n j) = false   k より前にルーチン、モード、タスクをアドレスで書く書き込みがない
InvS(m)      = ブロックのオブジェクトのオフセットが 0 か 1                              （PoleOffset.InvS）
eSt          = HandleEToBGCollision の最初の STA (zp),Y                                 （PoleUpd.UP.eSt）
eLd          = その前の命令、その LDA #                                                  （PoleUpd.UP.eLd）
rowB         = 2 つ目のブロックのバッファでの B の行: B − Block_Buffer_2、シンボルから   （PoleUpd.UP.rowB）
RowB(m)      := pc(m) = eSt ∧ Y(m) = rowB                                               （PoleEToBG.RowB）
NoW_B(m)     = m のステップは添字かポインタを通して B を書かない                         （PoleBcol.NoW）
```

## 歩き

`PoleUpd` の歩き（`PoleUpd.dCheck`）は 3 つ変わります。`PoleEnemy` の歩きは変わりません。

1. `eLd` で、`Y` の知らないビットが 4 つ以下なら、`Y` をその値に分けます（`PoleUpd.spE`）。この分け方はどの機械も覆います（`PoleUpd.cov_spE`）。なので `eSt` の書き込みは行を知っています。
2. 表のキーは、書き込みのポインタの下位バイトのビット 7 について状態が知っていることも持ちます（`PoleUpd.keyU`）。1 つ目のブロックのバッファへのポインタと 2 つ目へのポインタはまとめられません。これがないと、まとめたあと下位バイトは 1 つのビットしか知られず、書き込みの先は 3 つの行から `B` に届きえます。
3. `eSt` で歩きは、`B` の `PoleNear.missT`（状態が許すどの先も `B` をはずれる）か、`Y` が `rowB` と知られていること（`PoleUpd.rowOn`）を求めます。2 つ目の場合は `bKeep` が求められたまま残ります。

47 回目のラウンドに、プレイヤーの番号を知る歩きの試し（`pole-keep saved probe4` の、いまはプログラムにないモード）で測りました: 分けるだけだと、書き込みは `rowB` とそのあとの 2 つの行で失敗します。分けることとキーのビット（このファイルの歩きはいまこれをもちます）があると、`rowB` で、ポインタが 2 つ目のブロックのバッファにあるときだけ失敗します。

`pole-keep upd check`（このファイルの歩き）: 失敗 0、キー 179,702（46 回目: 141,179）、探索 164 秒、検査 `dCheck` 154 秒、多くて 4.5 GB。

## 主張

**1. `rowB` でなければ書き込みは `B` をはずれる**（`PoleEToBG.e_frames`。`PoleUpd.upd_frames` から）。検査 `keepCheckOf` と `dCheck`、そして `keepB` のもとで:

```
∀ n < ix g, InvS(all n) → ∀ k, noCtl_n(k) → frame(tr_n k) = frame(all n) → pc(tr_n k) = eSt → ¬ RowB(tr_n k) → NoW_B(tr_n k)
```

**2. 書き込みで `bKeep` が求められたまま残るところ**（`PoleEToBG.asked_e`）。`bKeep` の前提 `PoleUpd.ResidU` はいまこうです:

```
ResidU(M,i,k) := ResidH(M,i,k) ∧
  ( (pc ≠ st ∧ pc ≠ vSt ∧ pc ≠ eSt) ∨ ¬InvS(M) ∨ (pc ≠ vSt ∧ pc ≠ eSt ∧ ¬InvU(tr k)) ∨ (pc = eSt ∧ Y = rowB) ∨ ∃ j < k, CtlStore(tr j) )
```

ここで `pc` と `Y` は `tr k` のもの、`st` は更新の書き込み、`vSt` はつるの書き込みです。なので `ResidU(M,i,k) ∧ pc(tr k) = eSt ∧ InvS(M) ∧ noCtl(k) → RowB(tr k)`。

49 回目のラウンド（[1-1-f-6-17-32](f-6-17-32-PoleEToBGRead-ja.md)）: `ResidU` はもう項 `pc = eSt ∧ Y = rowB` をもたず、`asked_e` は残るところなしに成り立ちます（`PoleEToBGRead.not_asked`）。このラウンドの `ResidU` は 49 回目の `PoleEToBGRead.ResidU48` です。

**3. 46 回目のものより多くは求めない**（`PoleEToBG.residU_le`、`PoleUpd.residU_46`）。検査は `eSt ≠ st` と `eSt ≠ vSt` を示します（`PoleUpd.dCheck_e`）。`eSt` の外では新しい `ResidU` は古いものと同じで、`eSt` では古いものはどこでも成り立っていました。

`PoleUpdRun.bNoW_at` は `PoleUpd.upd_frames` を通して主張 1 を使います: `PoleHead.ResidH` のところで `ResidU` が成り立たないなら、そこは `InvU` のある更新の書き込みか、つるの書き込みか、`Y ≠ rowB` の `eSt` です（`PoleUpd.of_not_residU`）。`PoleUpd.dCheck` はいま、`eSt` が更新の書き込み、つるの書き込み、頭の 2 つの書き込み、パーサーの列の書き込みのどれでもないことも求めます（`dCheck_e`）。

## フィールド

* **狭めた:** `bKeep`（その前提 `PoleUpd.ResidU` が狭い）。`InvS` で始まるフレームで、ルーチン、モード、タスクの最初の書き込みより前の、`Y ≠ rowB` の `HandleEToBGCollision` の書き込みでは求めません。46 回目のフィールドより少なく求めます（主張 3）。
* **加えた:** なし。**除いた:** なし。

## 測ったこと

`pole-keep parser FM2 96`（ムービー。フレーム 900 から 1089 からの乱数の入力。最初の操作からの乱数の入力）:

| | ムービー | 乱数 900–1089 | 操作からの乱数 |
|---|---|---|---|
| 地上での `HandleEToBGCollision` のブロックのバッファへの書き込み | 0 | 0 | 0 |
| そのうち `Y = rowB` のもの | 0 | 0 | 0 |
| 48 回目の `bKeep` が求められる書き込み | 0 | 0 | 0 |
| そのうち `B` を書くもの | 0 | 0 | 0 |

## 証明していないこと

* `eSt` で `Y ≠ rowB` であること。コードはこれを除きます: `BlockBufferCollision` が敵の高さのバイトから行を作る前に、`SubtEnemyYPos` は同じバイトに定数を足し、その和を別の定数とくらべます。敵のコードは、和が小さくないときだけブロックを調べに進みます。その調べと書き込みのあいだで、高さのバイトを書くものはありません。これで `Y` は、ブロックのバッファの `rowB` より上の行か、バッファの最初の行のすぐ上の行になり、`rowB` にはなりません（コードから読んだこと。ムービーで測ったこと: `HandleEToBGCollision` への 10,745 回の入りはどれもこの道で来て、途中で高さのバイトを書くものはありませんでした）。歩きはこれを追いません: 歩きは、すべては知らないバイトを足すと知らないバイトにするので（`TaintRun.aadc`）、調べの結果を行の計算まで持ちません。
* コードにあるもう 1 つの理由（これも歩きは追いません）: 書き込みは、`BlockBufferCollision` が同じポインタと行を通して読んだメタタイルが、たたかれたブロックの空のメタタイルのときだけ起こります。先が `B` なら、その読みは `B` の値を返します。それはフレームの始まりでパーサーの列の 32 での余り（`PoleBcol.BInv`）で、フレームの中でも 32 以下なので、このメタタイルではありません。
* `InvS` で始まらないフレームでの、またはフレームの最初のそのような書き込みのあとでのこの書き込みでの `bKeep`、そして 46 回目のラウンドの残りのもの。`resAt` の書き込みでの `keepA`。`slots`。`coinBuf`、`readC`、`bufAll`、`keepB`、`stairRow`。

## 循環がないこと

| 定理 | 使う `PoleJoin.Run` のフィールド |
|---|---|
| `PoleEToBG.e_frames`、`PoleUpd.upd_frames` | `keep.cleanE`、`keepB` |
| `PoleEToBG.asked_e`、`PoleEToBG.residU_le` | なし |
| `PoleUpdRun.bNoW_at`、`Run.bNoW` | 46 回目と同じ |

**ファイル。** `Theorems/PoleEToBG.lean`（新しい）。`Theorems/PoleUpd.lean`（`UP.eSt`、`UP.eLd`、`UP.eZ`、`UP.rowB`、`spE`、`bit7`、`keyU`、`rowOn`、`residU`、`okU`、`searchD`、`cfgD`、`dCheck`、`cov_spE`、`y_of_rowOn`、`cov_spET`、`dCheck_e`、`ResidU`、`of_not_residU`、`notInv_of_residU`、`residU_46`、`upd_frame`、`upd_frames`）。`Theorems/PoleUpdRun.lean`（`bNoW_at`、`bNoW_I`）。`Theorems/PoleJoin.lean`（`bKeep` のコメント）。`Main.lean`（パーサーの 48 回目の数、`pole-keep upd places`、試し `pole-keep enemy idprobe`）。
