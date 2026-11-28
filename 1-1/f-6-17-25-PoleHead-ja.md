[← Back](README-ja.md) | [English](f-6-17-25-PoleHead.md) | [Japanese](f-6-17-25-PoleHead-ja.md)

# 頭がブロックのバッファに書くときはブロックのバッファの列を書かない

38 回目のラウンドから、フィールド `bKeep` は、エリアの解析の列の書き込み以外のポインタを通す書き込み（`STA (zp),Y`、`PoleNear.ResidB`）のすべてで、触るフレームまでの各フレームで求められていました。そのような書き込みはブロックのバッファの列 `B` を書かない（`PoleBcol.BcR`。[触るときのルーチンの書き込みのあとのブロックのバッファの列](f-6-17-22-PoleUncut-ja.md)）。本物の走りでは、地上でこれらのうち 2 つの書き込みだけが動きます。頭の書き込みと `BlockObjMT_Updater` の書き込みです。

頭の書き込みは、`PlayerHeadCollision` の書き込みで、ぶつかったブロックのブロックのバッファのマスを書きます。書き込み先は、ブロックのバッファのルーチンのポインタに、そのルーチンが高さから作った行を足したものです。`B` は 2 つ目のブロックのバッファのすぐあとのバイトです。この書き込みが `B` を書くのは、ポインタが 2 つ目のバッファの最初の列で、行がバッファの 13 行のすぐあとの行のときだけです。その行は、高さと足す量の和が 240 px から 255 px のときに出ます。頭の道では、高さは当たり判定のルーチンの検査の上限（207 px）より小さく、足す量は 32 px 以下なので、行はその行になりません。`CheckTopOfBlock` の書き込み（ぶつかったブロックの 1 行上のコインをとる）は、同じポインタの 1 行上に書きます。これが `B` を書くのは、高さと足す量の和が 16 px 未満のときだけです。頭の道で 16 px 未満の足す量は、しゃがまない大きいプレイヤーのもので、その頭の上限は 32 px です。ほかの足す量は 18 px です。このラウンドは、高さ、大きさ、しゃがみのフラグを追う歩きで、この 2 つを証明します。フィールドはそこではもう求めません。

## 言葉

```
m            = フレームの始めの機械、i はその入力、tr(k) := trace(m, i, k) はその k 番目の命令
ResidB(x)    := op(x) = STA (zp),Y ∧ pc(x) ≠ 解析の列の書き込み            （PoleNear.ResidB）
hSt          := 頭の書き込み: PlayerHeadCollision の中の、ブロックのバッファのルーチンのポインタを通す最初の STA (zp),Y
tSt          := CheckTopOfBlock の書き込み: そのポインタを通す最初の STA (zp),Y
InvS(m)      := m でブロックのオブジェクトのオフセット（SprDataOffset_Ctrl）のビット 1 から 7 が 0   （PoleOffset.InvS）
CtlStore(x)  := x の命令がルーチン、モード、タスクをアドレスで書く
NoW_B(x)     := x の命令の書き込み先 t で t < 0x2000 かつ t mod 2048 = B のものはない
BcR(x)       := （PoleKeepFar.farStore が片づける書き込みでない）→ NoW_B(x)
residH(pc, op) := op = STA (zp),Y ∧ pc ≠ 解析の書き込み ∧ pc ≠ hSt ∧ pc ≠ tSt
ResidH(m, i, k) := ResidB(tr k) ∧ ((pc(tr k) ≠ hSt ∧ pc(tr k) ≠ tSt) ∨ ¬ InvS(m) ∨ ∃ j, j < k ∧ CtlStore(tr j))
```

## 主張

`PoleHead.head_frame`。`m` から始まるフレームで、操作中に始まり（`FrameKeep.StartK`）、`InvS(m)` で始まり、命令が `FrameKeep.guardE` の `CleanK`（フィールド `keep.cleanE`）と `PoleTileKeep.KeepB`（フィールド `keepB` から）を満たすもの:

```
∀ k,  (∀ j, j < k → ¬ CtlStore(tr j))  →  frame(tr k) = frame(m)  →  pc(tr k) ≠ 解析の書き込み
      →  residH(pc(tr k), op(tr k)) = false  →  NoW_B(tr k)
```

`PoleHead.head_frames` は、`FrameKeep.Frames` の `InvS` で始まる各フレーム `n < ix g` で同じことを言います。ROM の検査は `PoleHead.hCheck sy m0` で、いまは `PoleNear.nCheck` の一部です（`nCheck = sCheck ∧ uCheck ∧ hCheck`）。

`PoleJoin.Run.bNoW`（引数は同じ）: `ResidB` の命令では、`ResidH` が成り立てばフィールド `bKeep`、そうでなければ `head_frames`（`PoleHead.of_not_residH` が `InvS(m)`、それより前に `CtlStore` がないこと、`residH = false` を与えます）。`ResidB` でないところは、前と同じく `PoleUncut` の歩きです。

## 証明

歩きは `PoleOffset` と `PoleStair` のもの（パート e の `SideRange` の表、`SideAcross.fixP` つきの `SideAcross.walkP`）で、フレームの始めから、ルーチン、モード、タスクをアドレスで書く最初の書き込みまで歩きます。次のものを持ちます。

* ガード `PoleOffset.guardO`（ブロックのオブジェクトのオフセットを守る）と始め `PoleOffset.startO`（そのビット 1 から 7 が 0 と分かる）。頭の当たりは、ブロックの状態をゼロページのオフセットの位置に書きます。オフセットが分かると、その書き込みはポインタと行のゼロページのバイトに届かないので、それらは頭の書き込みまで分かったままです。
* 分け方 `spH`（どの機械も覆います: `cov_spH`）:
  * プレイヤーの当たり判定のルーチン（`PlayerBGCollision` から `ErACM` まで）で高さを読むたびに、高さを、ルーチンが比べる高さ（コードから読む: 0、8、16、32、207、208、228 px）の間の、分かるビットのかたまりに分けます。こうして各比較が分かります。
  * そのルーチンで大きさかしゃがみのフラグを読むたびに、そのバイトを 0、1、2^j から 2^(j+1) − 1 のかたまりに分けます。こうして、足す量の大きさによる位置と頭の上限の添え字が合います。探索の表はこの 2 つのバイトを持ち、その鍵は頭の検査までそれらを持ちます。
  * ブロックのバッファのルーチンで高さに足す量を足すところと、バッファの下位バイトを足すところ（ブロックのバッファのアドレスのルーチンの中で、ブロックのバッファのルーチンがそれを呼んだとき）、そして、当たり判定のルーチンか頭の当たりの中の足し算で `A` の上の 4 ビットが分かるところで、`A` と `Y` をその値に分けます。抽象の足し算は、両方の項とキャリーが分かるときだけ結果が分かる（`TaintRun.aadc`）ので、足し算のあとで行とポインタの下位バイトが分かります。
  * 当たり判定のルーチン、頭の当たり、`ErACM` で、行のバイト（ゼロページのバイトで、コードから読む）を、分からないビットが 4 つ以下のときに読むと、そのバイトをその値に分けます。
  * ブロックのバッファのルーチンの入口で行のバイトを忘れ、当たり判定のルーチンを呼んだあとで高さと行のバイトを忘れます。
* 検査 `okH`: 添え字やポインタを通す書き込みで、解析の書き込みか、状態が許すどの書き込み先も `B` に当たらない（`PoleNear.missT`）か、`residH` の場所。

分け方は、その部分が状態の許すどの値も覆うことを計算機に確かめさせます（`splitB`）。なので覆う証明は短いです（`cov_splitB`、`cov_splitAY`）。表の鍵（`keyH`: 当たり判定のルーチンとそれが呼ぶルーチンの中で、行のビット 7、6、4 と、状態が知る高さとポインタのビット 7。ブロックのバッファのルーチンの中では `X`、`Y` と足す量の位置のバイトも）は、歩きが証明することの一部ではありません。

## フィールド

狭めたもの（38 回目のフィールドより求めることが少ない）:

```
bKeep : ∀ n, n < ix g → ∀ k, ResidH(seq(a + n), inp(a + n), k) → BcR(tr k)        （38 回目: ResidB(tr k) → BcR(tr k)）
```

足したフィールドも、なくしたフィールドもありません。頭の 2 つの書き込みでは、フィールドはまだ、`InvS` で始まらないフレームと、フレームでルーチン、モード、タスクを書く最初の書き込みのあとで求めます。ルートのどのフレームも `InvS` で始まります（`PoleOffset.invS_frames`、フィールド `keepB` と `bufAll` から）が、`Run.bNoW`（パート e の `SideAcrossRun` が使います）はその定理の仮定（`hcY`、`hwb`、`hmap`）を持ちません。切らない歩き（`PoleUncut` のように）も頭の書き込みで通ります（失敗 0、鍵 421,900）が、探すだけで 229 秒かかり、非公開の証明は探索のあとで表のすべての状態から歩きます。なので切る歩きを使います。そのような書き込みのあとに命令があるのは、触るフレームだけです（`keep.noStore`）。

引数: `route_1_1`、`Run.bNoW`、`Run.ctlR`、`Run.ctl6` は変わりません。`PoleNear.nCheck` は `PoleUncut` から `PoleHead` に移り、新しい部分 `hCheck` を持ちます（`nCheck_s`、`nCheck_u`、`nCheck_h`、`nCheck_of`）。新しい非公開の証明は `Proof.PoleHead.pole_head_walk : PoleHead.hCheck sy ctx = true` です。`Proof.PoleNear` は `sCheck ∧ uCheck` をネイティブに証明し、`nCheck` を両方から出します。

## 測ったもの

ROM で（ネイティブに。地上のフレームの歩き）:

| 検査 | 結果 | 時間、メモリ |
|---|---|---|
| 歩きの探索、2 つの書き込みを求める（`pole-keep head check`） | 失敗 0、鍵 141,323 | 48 秒、0.98 GB |
| `hCheck`（`pole-keep head check`） | 真 | 57 秒 |
| 大きさとしゃがみのフラグを分けない同じ歩き、頭の書き込みを求める | 失敗 0、鍵 143,812 | 80 秒（負荷のもとで） |
| 同じもの、`CheckTopOfBlock` の書き込みも求める | そこで失敗 16 | |
| 切らない歩き、頭の書き込みを求める、大きさを分けない | 失敗 0、鍵 421,900 | 探すだけで 229 秒（負荷のもとで）、2.85 GB |
| 全部の `prove.py` での非公開の `Proof.PoleHead` | 通った | 74 秒（負荷の多い前の実行で 99 秒） |
| 非公開の `Proof.PoleNear`（`sCheck ∧ uCheck`、そのあと `nCheck`） | 通った | 107 秒（前の実行で 148 秒。40 回目: 146 秒） |

大きさとしゃがみのフラグを分けないと、歩きの状態は、足す量の大きさによる位置と頭の上限の添え字が同じ 2 つのバイトから来ることを知りません。大きさ 0 でしゃがまないとき、足す量は 4 px で上限は 32 px ですが、その足す量と別の上限を持つ状態が、高さ 8 px 未満で頭の検査に来ます。すると行のバイトは行 0 の 32 px 上で、`CheckTopOfBlock` でその 1 つ上の行（256 を法として）が `B` の行です。分けて、表がその 2 つのバイトを持つと（探索の正規化はゼロページの外の RAM を忘れます）、書き込みは通ります。

`pole-keep parser FM2 96`（終了コード 0）:

| | TAS | ランダム 900–1089 | 最初の操作からのランダム |
|---|---|---|---|
| 操作中に始まるフレーム | 719 | 14,318 | 25,980 |
| 地上の、解析のもの以外のポインタを通す書き込み（38 回目の `bKeep`） | 4 | 16 | 22 |
| そのうち頭の書き込み | 2 | 4 | 11 |
| そのうち `CheckTopOfBlock` の書き込み | 0 | 0 | 0 |
| `InvS` で始まらないフレームの頭の書き込み | 0 | 0 | 0 |
| フレームでルーチン、モード、タスクを書く最初の書き込みのあとの頭の書き込み | 0 | 0 | 0 |
| 狭めた `bKeep` を求める書き込み（`ResidH`） | 2 | 12 | 11 |
| そのうち `BcR` が偽のもの | 0 | 0 | 0 |

このほかの検査（`pole-frame-check`、`pole-rule-check`、`pole-read-check`、`pole-height-check`、`pole-far-check`、`pole-keep check`、`search`、`ctl`、`coin`、`bcol`、`near-check`、`offset-check`、`stair-check`、`uncut-check`、`floor check`、`floor q0`、`floor r-once`、`castle pre`、`castle search`、`castle check`、`head check`、動画とフレーム 1089 からの `route-check`）も最後のバイナリで動かし、終了コード 0 で終わりました。`FrameKeep` のガードは変えていないので、`keep-frames-check` と `up-clean-u` は動かしていません。

`ResidB` のほかの書き込みでも求めると、歩き（分けるもの）は 4 つの場所で失敗します。なのでそれらは `ResidH` に残ります:

| 書き込み | 失敗 | 歩きが書き込み先を知らない理由 |
|---|---|---|
| `ErACM`（触ったコインか斧） | 21 | 横の検査で高さ 216 px から 227 px、足す量 24 px のとき、行はバッファの 13 行のすぐあとの行で、ポインタは 2 つ目のバッファの最初の列になりえます。そのときコインの検査は `B` そのものを読みます。なので `ErACM` が `B` を書くのは、`B` がコインのタイルだったときだけです。歩きは `B` を知りません（`B` が 32 未満であることは `bKeep` が保つものです）。 |
| `BlockObjMT_Updater` | 6 | ポインタの下位バイトと行は、ブロックのオブジェクトがとっておいたバイト（`Block_BBuf_Low`、`Block_Orig_YPos`）から来ます。それは前のフレームで頭の当たりが書いたものです。 |
| ツタの書き込み | 2 | 行はツタの高さから来ます。歩きはそれを追いません。 |
| `HandleEToBGCollision` | 6 | 行は敵の高さから来ます。歩きはそれを追いません。 |

## 証明していないこと

* `ResidH` の場所での `bKeep`: `ErACM`、`BlockObjMT_Updater`、ツタ、`HandleEToBGCollision` の書き込みと、`InvS` で始まらないフレームか、フレームでルーチン、モード、タスクをアドレスで書く最初の書き込みのあとの、頭の 2 つの書き込み。そこで偽になるところは測って 0（上）。
* `stairRow`、`coinBuf`、`readC`、`bufAll`、`keepB`: 変わらない。

43 回目のラウンド（[ブロックのオブジェクトがブロックのバッファに書くときはブロックのバッファの列を書かない](f-6-17-26-PoleUpd-ja.md)）: ブロックのオブジェクトの保存されたバイトが許される値をもつところで、`BlockObjMT_Updater` の書き込みを証明しました（`PoleUpd.ResidU`）。`PoleUpd` の歩きは、この歩きに分け方と検査を足したもので、頭の 2 つの書き込みも証明します。なので 43 回目から `PoleNear.nCheck` は `hCheck` のかわりに `PoleUpd.dCheck` をもち（`PoleUpd` で定義）、`Proof.PoleHead` はもう作りません。

**ファイル.** `Theorems/PoleHead.lean`（新しい）、`Theorems/PoleUncut.lean`（`PoleNear.nCheck` を外に移した）、`Theorems/PoleJoin.lean`（`bKeep`、`Run.bNoW`）、`Main.lean`（`genPoleHead`、`genPoleNear`、`pole-keep head`、解析の 42 回目の数え）。
