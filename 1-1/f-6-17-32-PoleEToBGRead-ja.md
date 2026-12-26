[← Back](README-ja.md) | [English](f-6-17-32-PoleEToBGRead.md) | [Japanese](f-6-17-32-PoleEToBGRead-ja.md)

# 敵の下の空のブロックは、敵のブロックを読むところで列が 32 より小さければ、どの行でもブロックのバッファの列をはずれる

プレイヤーが下からたたいたばかりのブロックの上に敵が立つと、`HandleEToBGCollision` は敵のブロックのポインタを通して、ブロックのバッファに空のメタタイルを書きます（`STA (zp),Y`）。48 回目のラウンド（[1-1-f-6-17-31](f-6-17-31-PoleEToBG-ja.md)）はこの書き込みを、その行 `Y` が 2 つ目のブロックのバッファでの `B` の行であるところを除いて片づけました。そこではフィールド `bKeep` が求められたまま残りました。

コードはその行を 2 つのやり方で除いていて、48 回目のラウンドはその両方を挙げました。このラウンドは 2 つ目を追います。書き込みは、`BlockBufferCollision` が同じポインタと同じ行を通して読んだメタタイルが、たたかれたブロックの空のメタタイルのときだけ起こります。先が `B`（`BlockBufferColumnPos`）なら、その読みは `B` そのものを返します。`B` は 32 より小さく、空のメタタイルはそうではありません。

`PoleUpd` の歩きは `B` を知りません。`B` はその見張りが守るバイトに入っておらず、守らせると、示したいこと（添字かポインタを通すどの書き込みも `B` を書かない）を求めることになります。そこでこのラウンドは 1 つの状態についてのフィールド `rdB` を加えます: その読みで、`Y` が `B` の行なら、`B` は 32 より小さい。これがあると 2 つ目の歩きが、どの行でもこの書き込みを片づけます。ブロックのオブジェクトのオフセットが 0 か 1 で始まるフレームで、ルーチン、モード、タスクの最初の書き込みより前では、`bKeep` はもうこの書き込みで求められません。

また、`bKeep` はいま、ブロックのオブジェクトのオフセットが 0 か 1 で始まるフレームでだけ求められます。触るフレームまでのどのフレームもそう始まることは、`bKeep` を使わない定理が示します（主張 4）。なのでこの書き込みで `bKeep` が求められるのは、触るフレームの、ルーチン、モード、タスクの最初の書き込みのあとだけです。

## 言葉

```
tr_n(k)      := trace(all n, inp n, k)              フレーム n の k 番目の命令
noCtl_n(k)   := ∀ j < k, CtlStore(tr_n j) = false   k より前にルーチン、モード、タスクをアドレスで書く書き込みがない
InvS(m)      = ブロックのオブジェクトのオフセットが 0 か 1                                （PoleOffset.InvS）
rd           = BlockBufferCollision の、高さへの足し算のあとの最初の LDA (zp),Y:
               ポインタと行のところのメタタイルの読み                                       （PoleUpd.UP.rd）
eSt          = HandleEToBGCollision の最初の STA (zp),Y                                   （PoleUpd.UP.eSt）
rowB         = 2 つ目のブロックのバッファでの B の行: B − Block_Buffer_2、シンボルから     （PoleUpd.UP.rowB）
bLo          = Block_Buffer_2 の下位バイト、シンボルから                                   （PoleUpd.UP.bLo）
B(m)         = m のバイト BlockBufferColumnPos                                              （RAM の添字 PoleUpd.UP.bI = PoleBcol.Bc.bI）
RdB(m)       := pc(m) = rd → Y(m) = rowB → B(m) < 32                                       （PoleUpd.RdB）
NoW_B(m)     = m のステップは添字かポインタを通して B を書かない                           （PoleBcol.NoW）
RowB(m)      := pc(m) = eSt ∧ Y(m) = rowB                                                  （PoleEToBG.RowB）
```

## 歩き

48 回目のラウンドの歩き（`PoleUpd.dCheck` の最初の部分）はそのままです。フレーム全体の 2 つ目の歩き（`PoleUpd.rCheck`、いまは `dCheck` の最後の部分）は、同じ 2 つの状態から同じ見張りで始まり、3 つのことが違います。

1. **分け方**（`PoleUpd.spR`）。`rd` で `Y` が `rowB` と知られているとき、歩きは `B` のバイトを上の 3 ビットが 0 のものとし（`PoleUpd.refB`）、ポインタの下位バイトを [0, bLo)、{bLo}、[bLo + 1, 256) の、知られたビットのブロックに分けます（`PoleUpd.piecesP`）。ほかのところでは 1 つ目の歩きと同じに分けます（`spE`）。この分け方は `RdB` をもつどの機械も覆います（`PoleUpd.cov_spR`、`SideAcross.CovH`）。
2. **キー**（`PoleUpd.keyR`）。`HandleEToBGCollision` の前の呼び出しで、次の命令がそこへ分岐するもの（`ChkUnderEnemy` の呼び出し、`PoleUpd.UP.rgLo`）から `eSt` まで、pc かスタックの戻り先で決めて（`PoleUpd.inRg`）、キーは行のバイトについて状態が知っていることと、行が `rowB` でありうるところでは、ポインタの下位バイトが 3 つのどの分け目にあるか（`PoleUpd.pieceOf`）ももちます。なので歩きは、読みと書き込みのあいだで 3 つの分け目をまとめません。
3. **調べ**（`PoleUpd.okR`）。`eSt` で、どの行でも `B` の `PoleNear.missT`（状態が許すどの先も `B` をはずれる）を求めます。ほかのところでは何も求めません。

分け目 {bLo} では読みの先は `B` なので、読みは上の 3 ビットが 0 のバイトを返します。すると `ChkForNonSolids` のくらべと、`HandleEToBGCollision` の空のメタタイルとのくらべは「等しくない」になり（`TaintRun.aeqTri`: 知られたビットが違う）、歩きはその分け目から書き込みに着きません。ほかの 2 つの分け目では先は `B` ではありません。

`pole-keep upd check`: 1 つ目の歩き: 失敗 0、キー 179,702、探索 140 秒。2 つ目の歩き: 失敗 0、キー 181,618（1 つ目の歩き: 179,702）、探索 162 秒。検査 `dCheck`（両方の歩き）305 秒。多くて 4.5 GB。

## 主張

**1. どの行でも書き込みは `B` をはずれる**（`PoleUpd.e_framesR`、`PoleEToBGRead.e_all`。`PoleUpd.e_frame` と `PoleUpd.ok_prefixR` から）。検査 `keepCheckOf` と `dCheck`、`keepB` と `rdB` のもとで:

```
∀ n < ix g, InvS(all n) → ∀ k, noCtl_n(k) → frame(tr_n k) = frame(all n) → pc(tr_n k) = eSt → NoW_B(tr_n k)
```

**2. それらのフレームでは書き込みで `bKeep` は求められない**（`PoleEToBGRead.not_asked`）。`bKeep` の前提 `PoleUpd.ResidU` はいまこうです:

```
ResidU(M,i,k) := ResidH(M,i,k) ∧
  ( (pc ≠ st ∧ pc ≠ vSt ∧ pc ≠ eSt) ∨ ¬InvS(M) ∨ (pc ≠ vSt ∧ pc ≠ eSt ∧ ¬InvU(tr k)) ∨ ∃ j < k, CtlStore(tr j) )
```

ここで `pc` は `tr k` のもの、`st` は更新の書き込み、`vSt` はつるの書き込みです。なので `ResidU(M,i,k) ∧ pc(tr k) = eSt ∧ InvS(M) ∧ noCtl(k) → False`。

**3. 48 回目のものより多くは求めない**（`PoleEToBGRead.residU_48`、`PoleEToBGRead.residU48_e`）。`ResidU48` を 48 回目の前提（同じもので、項 `pc = eSt ∧ Y = rowB` をもつ）とすると: `ResidU → ResidU48`、そして `ResidU48 ∧ ¬ResidU → RowB(tr k)`。

**4. `bKeep` は `InvS` で始まるフレームでだけ求められる**（フィールドの新しい前提。`PoleJoin.Run.invS`、`PoleJoin.Run.bNoW`）。触るフレームまでのどのフレームも `InvS` で始まります: `PoleOffset.invS_frames`（38 回目のラウンド）が、フィールド `keepB` と `bufAll`、2 つのバイトをもつフレームの歩きの検査、操作の始めの 2 つのバイトと地図からそれを示します。`bKeep` は使いません。`Run.bNoW` はいまこの 3 つ（`hcY`、`hwb`、`hmap`）をとります（それを使う 3 つ、`Run.ctlR`、`PoleParserRun.tilesCol_run`、`SideAcrossRun.Run.factsK` はそれらをもっています）。触るフレームより前のフレームには、ルーチン、モード、タスクをアドレスで書く書き込みがありません（`keep.noStore`）。なので:

```
pc(tr_n k) = eSt の (n, k) で bKeep が求められる  →  n = ix g − 1 ∧ ∃ j < k, CtlStore(tr_n j)
```

`PoleUpdRun.bNoW_at` は主張 1 を使います: `PoleHead.ResidH` のところで `ResidU` が成り立たず、pc が `eSt` なら `PoleUpd.e_framesR` で、ほかのそのようなところでは 1 つ目の歩きで（`PoleUpd.upd_frames`、変わらない）。48 回目のラウンドの定理（`PoleUpd.upd_frames`、`PoleEToBG.e_frames`）はその主張を保ち、`rdB` を使いません。

## フィールド

* **狭めた:** `bKeep`（その前提 `PoleUpd.ResidU` が狭い）。`InvS` で始まるフレームで、ルーチン、モード、タスクの最初の書き込みより前の `HandleEToBGCollision` の書き込みでは、どの行でも求めません。48 回目のフィールドより少なく求めます（主張 3）。
* **狭めた:** `bKeep` をさらに: `InvS` で始まるフレームでだけ、どのところでも求めます（新しい前提 `InvS(all n)`。主張 4）。
* **加えた:** `rdB`（1 つの状態）: `∀ n < ix g, ∀ k, noCtl_n(k) → RdB(tr_n k)`。
* **除いた:** なし。
* あわせると 48 回目のフィールドより弱くはありません: `Y = rowB` の `rd` で `B` が 32 以上になる走りでは、48 回目の `bKeep` が成り立っても `rdB` は成り立ちません。

## 測ったこと

`pole-keep parser FM2 96`（ムービー。フレーム 900 から 1089 からの乱数の入力。最初の操作からの乱数の入力）:

| | ムービー | 乱数 900–1089 | 操作からの乱数 |
|---|---|---|---|
| 地上で始まるフレーム | 608 | 14,318 | 25,980 |
| そのうち `InvS` なし（37 回目の数: 操作で始まるフレーム） | 0 | 0 | 0 |
| 地上でルーチン、モード、タスクの書き込みがあるフレーム | 2 | 14 | 17 |
| 最初のそのような書き込みのあとの命令 | 4,205 | 15,892 | 25,472 |
| 地上のフレームでの、`BlockBufferCollision` のポインタを通す読み（`rd`） | 5,528 | 80,878 | 144,401 |
| そのうち `Y` が `B` の行 | 0 | 0 | 0 |
| そのうち `rdB` が求められるもの（`Y` が `B` の行、フレームの最初のそのような書き込みより前） | 0 | 0 | 0 |
| `B` が 32 以上の `rd` での読み、どの行でも | 0 | 0 | 0 |
| `HandleEToBGCollision` のブロックのバッファへの書き込み（それらのフレームのすべての命令） | 0 | 0 | 0 |
| 49 回目の `bKeep` が求められる書き込み | 0 | 0 | 0 |
| （48 回目: `bKeep` が求められる書き込み） | 0 | 0 | 0 |

なのでこれらの走りでは、書き込みには、触るフレームのルーチンの書き込みのあとでも、一度も着きません。読みで `Y` が `B` の行になることはなく、どの読みでも `B` は 32 より小さい。

## 証明していないこと

* `rdB`。`B` は `BlockBufferColumnPos` です。触るフレームまでの各フレームの始まりで、`B` はパーサーの列の 32 での余りです（`PoleBcol.BInv`。操作の始めの `BInv` と `Run.bNoW` から `PoleBcol.frames_bcol` が示す）。なので 32 より小さい。フレームの中でコードが `B` を書くのはパーサーの列の歩み（`IncrementColumnPos`: 1 を足し、それから 32 より小さくする `AND`）だけなので、`B` が 32 になるのはその 2 つの命令のあいだだけで、読み `rd` はそのあいだにありません。証明では追っていません。`PoleBcol` の歩きは 32 の分け目のそれぞれで `B` をちょうど知っています: 試し `pole-keep upd rdb`（証明の一部ではない）は、`rd` でのその状態を 3,776 見つけ（表の 1,505,736 の状態と各分け目の 2 つの始まりから）、どれも `B` が 32 より小さいと知っています。なので、その歩きに `rd` での調べを足せば、それより前にパーサーのもの以外の添字かポインタを通す書き込みが `B` を書かない命令まで（`PoleUpdRun.joint_frameP` の帰納法がそこで `RdB` を運び、`PoleUpd.ok_prefixR` はその命令までだけ `RdB` を求める）`rdB` が出ます。それにはフレームが `PoleBcol.BInv` で始まることが要ります。`PoleUpdRun.bNoW_of` は `InvS` で始まり `InvU` と `BInv` なしで始まるフレーム（フィールドの `AskedU` の側）も扱い、そこでは `ResidU` が書き込みを残さなければなりません。このラウンドはその調べを足していません。
* 書き込みの行が `SubtEnemyYPos` の高さの調べから `rowB` にならないこと（48 回目のラウンドの 1 つ目の理由）: 歩きは敵の高さのバイトと行の関係を持たず、`EnemyToBGCollisionDet` の始めでは、歩きの状態の多くで敵の添字 `X` が知られていません（1 つ目の歩きの表で、そこの 8 つの状態のうち 6 つ）。
* 触るフレームの、ルーチン、モード、タスクの最初の書き込みのあとでのこの書き込みでの `bKeep`（触ることはプレイヤーのコードでルーチンを書き、敵のコードはフレームの中でそのあとに動く）。証明には、そのフレームの残りを、`B` とポインタを追って歩くことが要ります（`PoleUncut` のように切らずに、2 つ目の歩きの分け方とキーで）。測ったこと（上）: 書き込みはどのフレームでも、触るフレームのルーチンの書き込みのあとでも、着きません（そのようなフレーム 2、14、17、書き込みのあとの命令 4,205、15,892、25,472）。
* 48 回目のラウンドの残りのもの。`resAt` の書き込みでの `keepA`。`slots`。`coinBuf`、`readC`、`bufAll`、`keepB`、`stairRow`。

## 循環がないこと

| 定理 | 使う `PoleJoin.Run` のフィールド |
|---|---|
| `PoleUpd.e_framesR`、`PoleEToBGRead.e_all` | `keep.cleanE`、`keepB`、`rdB` |
| `PoleEToBGRead.not_asked`、`residU_48`、`residU48_e` | なし |
| `PoleUpd.upd_frames`、`PoleEToBG.e_frames` | `keep.cleanE`、`keepB`（48 回目と同じ） |
| `PoleJoin.Run.invS`（`PoleOffset.invS_frames`） | `keepB`、`bufAll`（`bKeep` ではない） |
| `PoleUpdRun.bNoW_at`、`bNoW_I`、`jointN`、`joint_frames`、`invU_run`、`askedU_none`、`bNoW_of`。`Run.invUAll`、`Run.askedUNone` | 48 回目と同じもの、そして `rdB` |
| `Run.bNoW` | 48 回目と同じもの、そして `rdB` と `bufAll`（`Run.invS` を通して） |

**ファイル。** `Theorems/PoleEToBGRead.lean`（新しい）。`Theorems/PoleUpd.lean`（`UP.rd`、`UP.bLo`、`UP.rgLo`、`UP.bI`、`callBr`、`piecesP`、`refB`、`spR`、`inRg`、`pieceOf`、`keyR`、`okR`、`searchR`、`cfgR`、`rCheck`、`dCheck`、`RdBU`、`RdB`、`mem_lo32`、`cov_spR`、`cov_spRT`、`inv_prefix`（前提 `H` つき）、`ok_prefixR`、`dCheck_r`、`ResidU`、`of_not_residU`、`notInv_of_residU`、`residU_46`、`e_frame`、`e_framesR`）。`Theorems/PoleUpdRun.lean`（`bNoW_at`、`bNoW_I`、`jointN`、`joint_frames`、`invU_run`、`askedU_none`、`bNoW_of`）。`Theorems/PoleEToBG.lean`（`asked_e`: いまは何も残らない）。`Theorems/PoleJoin.lean`（フィールド `rdB`。前提 `InvS` をもつフィールド `bKeep`。`Run.invS`（新しい）。`hcY`、`hwb`、`hmap` をとる `Run.bNoW`。`hS` をとる `Run.bKeep3`。`Run.invUAll`、`Run.ctlR`）。`Theorems/PoleParserRun.lean`（`tilesCol_run`）。`Theorems/SideAcrossRun.lean`（`Run.factsK`）。`Main.lean`（パーサーの 49 回目の数、`pole-keep upd places`、`pole-keep upd check`、試し `pole-keep upd at` と `pole-keep upd rdb`）。
