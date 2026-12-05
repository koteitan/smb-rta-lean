[← Back](README-ja.md) | [English](f-6-17-26-PoleUpd.md) | [Japanese](f-6-17-26-PoleUpd-ja.md)

# ブロックのオブジェクトがブロックのバッファに書くときはブロックのバッファの列を書かない

42 回目のラウンドから、フィールド `bKeep` は `PoleHead.ResidH` のポインタを通す書き込み（`STA (zp),Y`）で求められています（[頭の書き込み](f-6-17-25-PoleHead-ja.md)）。そのような書き込みはブロックのバッファの列 `B` を書かない（`PoleBcol.BcR`）。本物の走りでは、このうち地上で動くのは `BlockObjMT_Updater` の書き込みだけです。これは、ブロックのオブジェクト（ぶつかったブロックか、レンガのかけら）のメタタイルを、オブジェクトのフラグが求めるときにブロックのバッファに書きます。そのポインタと行は、そのフレームで作られたものではありません。ブロックとの頭の当たり（`PlayerHeadCollision`）が、2 つのブロックのオブジェクトのそれぞれについて、2 つのバイト（ポインタの下位バイトと行）として保存します。書き込むルーチンは、それを同じフレーム（レンガ）か、あとのフレーム（はねかえりが終わるとき）で読みます。

このラウンドは、保存された 4 つのバイトのフレームをまたぐ不変条件で、この書き込みを証明します。ブロックのオブジェクトのオフセットが 0 か 1 で始まるフレーム（`PoleOffset.InvS`）で、ルーチン、モード、タスクをアドレスで書く最初の書き込みより前で、保存されたバイトが許される値をもつところ（`PoleUpd.InvU`）では、この書き込みは `B` を書きません。フィールドはそこではもう求めません。`InvU` は操作の始めで成り立ちます（エリアの切り替えの行から）。頭の 2 つの保存のほかに、添字かポインタを通す書き込みが保存されたバイトを書かなければ（`PoleUpd.KeepU`）、各ステップは `InvU` を保ちます。この最後の条件は証明していません。

## 言葉

```
m            = フレームの始めの機械、i はその入力、tr(k) := trace(m, i, k) はその k 番目の命令
yS(x), lS(x) = ブロックのオブジェクト x ∈ {0, 1} の保存された行と保存された下位バイト（書き込むルーチンの 2 つの読み込みから読む RAM のバイト）
rB           = 2 つ目のブロックのバッファでの B の行: B − 2 つ目のブロックのバッファの始め = 208（16 px の行が 13 行）
Rows         := [0, rB − 16] ∪ [rB + 16, 255]          （rB から 15 以内でない行）
Lows         := [b₁, b₁ + 15] ∪ [b₂, b₂ + 15]           （bᵢ = ブロックのバッファ i の下位バイト: その最初の行の 16 列）
InvU(m)      := ∀ x < 2,  yS(x) ∈ Rows ∧ lS(x) ∈ Lows                                        （PoleUpd.InvU）
uSt          := 書き込むルーチンの書き込み: BlockObjMT_Updater の最初の STA (zp),Y
saves        := 頭の 2 つの保存: PlayerHeadCollision の yS と lS への STA abs,X
KeepU(x)     := （保存されたバイトの PoleKeepFar.farStore が false）→ pc(x) ∉ saves →
                x の添字かポインタを通す書き込みの書き込み先 t で、t < 0x2000 かつ t mod 2048 が保存されたバイトのものはない      （PoleUpd.KeepU）
ResidH(m, i, k) := 42 回目のラウンドの場所                                                  （PoleHead.ResidH）
ResidU(m, i, k) := ResidH(m, i, k) ∧ (pc(tr k) ≠ uSt ∨ ¬ InvS(m) ∨ ¬ InvU(tr k) ∨ ∃ j, j < k ∧ CtlStore(tr j))   （PoleUpd.ResidU）
residU(pc, op)  := residH(pc, op) ∧ pc ≠ uSt
```

`B` は 2 つ目のブロックのバッファのすぐあとのバイトです。書き込むルーチンの書き込み先 `256·hi + lS(x) + yS(x)`（hi はルーチンが置く上位バイト）が `B` になるのは、`lS(x) + yS(x) = b₂ + rB` のときだけです。`InvU` があれば、この和は `b₂ + 15 + rB − 16` 以下か、`b₂ + rB + 16` 以上か、`b₁ + 15 + 255 < b₂ + rB` より小さいです。

## 主張

`PoleUpd.upd_frame`。`m` から始まるフレームで、操作中に始まり（`FrameKeep.StartK`）、`InvS(m)` で始まり、命令が `FrameKeep.guardE` の `CleanK`（フィールド `keep.cleanE`）と `PoleTileKeep.KeepB`（フィールド `keepB` から）を満たすもの:

```
(1)  InvU(m) → ∀ d,  (∀ j < d, ¬ CtlStore(tr j)) → (∀ j < d, KeepU(tr j)) → InvU(tr d)
(2)  ∀ k,  (∀ j < k, ¬ CtlStore(tr j)) → frame(tr k) = frame(m) → pc(tr k) ≠ 解析の書き込み
          → residU(pc(tr k), op(tr k)) = false → (pc(tr k) ≠ uSt ∨ InvU(tr k)) → NoW_B(tr k)
```

`PoleUpd.inv_frame`: `InvS(m)`、`InvU(m)` で始まり、すべての命令で `KeepU` が成り立ち、`CtlStore` のないフレームは `InvU` で終わります。`PoleUpd.upd_frames` は、`FrameKeep.Frames` の `InvS` で始まる各フレーム `n < ix g` での `upd_frame` です。`PoleUpd.invU_frames`: `InvU(seq 0)` が成り立ち、各フレームが `InvS` で始まり、触るフレームより前のフレームの命令が `KeepU` を満たすなら、各フレーム `n < ix g` は `InvU` で始まります（触るフレームより前のフレームに `CtlStore` はない: `Frames.noStore`）。`PoleUpd.invU_all`: そのとき、フレームの最初の `CtlStore` までの各命令でも、その前の命令で `KeepU` が成り立てば `InvU` が成り立ちます。

`PoleUpdCtl.invU₀`: ルートの本物の走りで、地上の操作の始めの機械は `InvU` をもちます。サイドの土管から出る切り替えの行から証明します（`PoleTileCtl.watch₀` と同じ。検査は `PoleUpdCtl.invCheckK`、非公開の証明は `Proof.PoleUpdCtl.pole_upd_rows`）。

`PoleJoin.Run.bNoW`（形は同じ）: `ResidB` の命令では、`ResidU` が成り立つところはフィールド `bKeep`、`ResidH` の外の頭の 2 つの書き込みと `ResidU` の外の書き込むルーチンの書き込みはこのファイルの歩き（`upd_frames`）、`ResidB` の外は前と同じく `PoleUncut` の歩きです。`PoleJoin.Run.invUAll`: 操作の始めの `InvU`（`hU0`）、すべての命令の `KeepU`（`hK`）、`PoleOffset.invS_frames` の仮定（`hcY`、`hwb`、`hmap`）から、フレームの最初の `CtlStore` までの各命令で `InvU` が成り立ちます。これがあれば、触るフレームの最初の `CtlStore` より前では、`ResidU` は書き込むルーチンの書き込みで何も求めません。

## 証明

歩きは `PoleHead` のもの（42 回目のラウンド: `PoleOffset.guardO`、`PoleOffset.startO`、高さと大きさとしゃがみのフラグの分け方 `PoleHead.spH`、表のキー `PoleHead.keyH`）に、3 つを足したものです:

* 分け方 `spU`: 書き込むルーチンの 2 つの読み込み（保存された下位バイトと保存された行の `LDA abs,X`）で、`X` をその値に分け、読むバイトを、許される範囲の端のあいだの、ビットが分かるかたまりに分けます。どのかたまりも、すべて許される値か、すべて許されない値です。これは機械についての仮定なしに、すべての機械をおおいます（`cov_spU`）。
* 書き込むルーチンの書き込みでの検査: `B` について `PoleNear.missT`（状態が許すどの書き込み先も `B` でない）か、状態の保存されたバイトに許される値がない（`outB`。そのとき機械は `InvU` をもたない: `not_inv_of_outB`）。ポインタの下位バイトと行が範囲の中のかたまりなら、書き込み先の範囲は `B` をはずれます。
* すべての状態で、検査 `okW` は保存されたバイトについて求めます: ステップがどれも書かない（`StepWrites.keepOK`）か、命令が頭の 2 つの保存のほかの、添字かポインタを通す書き込み（それは `KeepU` として機械に求める）か、`X` をその値に分けたとき、すべての後続（`FrameKeep.kstep`）で、ステップが書くかもしれない保存されたバイトが許される値だけをもつ。こうして、命令が `KeepU` を満たすステップは `InvU` を保ちます（`okW_spec`。`AfterKeep.s_kstepL`、`StepWrites.keep_step`、`PoleKeepFar.far_locs` を使う）。

`inv_prefix` は、フレームの歩きにそって機械の性質を運びます（`PoleStair.ok_prefixH` の帰納法に性質を足したもの）: 検査が成り立つおおう状態からの各ステップがその性質を保つなら、性質は続きます。`InvU` と `KeepU` で (1) が出ます。(2) はその命令での検査です。`upd_frame` と `PipeEntryRule.frame_trace` から `inv_frame` が出て、`invU_frames` は `Frames.next` によるフレームの帰納法です。

検査 `PoleUpd.dCheck` は、保存されたバイトがスタックのあとにあることと、書き込むルーチンの書き込みが頭の 2 つの書き込みのどちらでもないことも求めます。このラウンドから `PoleNear.nCheck = sCheck ∧ uCheck ∧ dCheck` です（`nCheck_s`、`nCheck_u`、`nCheck_d`、`nCheck_of`。`PoleUpd` に移した）。`PoleUpd` の歩きは `PoleHead.hCheck` が証明したことをすべて証明するので、`hCheck` はもうその一部ではなく、`Proof.PoleHead` はもう作りません。

## フィールド

狭めました（42 回目のラウンドのフィールドより求めるものが少ない: `PoleUpd.residU_old`）:

```
bKeep : ∀ n, n < ix g → ∀ k, ResidU(seq(a + n), inp(a + n), k) → BcR(tr k)        （42 回目: ResidH(…) → BcR(tr k)）
```

フィールドは足しても消してもいません。`KeepU` は `invU_frames`、`invU_all`、`Run.invUAll` の仮定で、フィールドではありません。書き込むルーチンの書き込みでは、`InvS` で始まらないフレーム、ルーチン、モード、タスクの最初の書き込みのあと、機械が `InvU` をもたないところで、フィールドはまだ求められます。`Run.bNoW` は `PoleOffset.invS_frames` と `invU_all` の仮定をとれません（パート e の `SideAcrossRun` がその形を使う）。なので、これらの部分はフィールドに残ります。ルートでは、はじめの 2 つは 42 回目と同じで、3 つ目は `KeepU` が成り立てば空です（`Run.invUAll`）。

`KeepU` を証明しない理由: すべての書き込みで歩きに求めると、22 か所で失敗します。どれも、1 フレームの歩きが添字を知らない、添字かポインタを通す書き込みです。2 つの画面のバッファへの書き込み（添字はバッファのオフセットで、フレームをまたいで生きるバイト）、RAM の同じページにある敵の表への書き込み（添字は敵のスロット）、ポインタを通す 4 つの書き込み（つたのもの、`ErACM` のもの、`HandleEToBGCollision` のもの、もう 1 つ）です。抽象状態の `STA (zp),Y` のアドレスは、ポインタが分かるときだけ分かります。これは、RAM の同じページのバイトであるブロックのオブジェクトのオフセットについてのフィールド `keepB` と同じ種類の事実です。

形: `route_1_1`、`Run.bNoW`、`Run.ctlR`、`Run.ctl6` は変わりません。新しい非公開の証明は `Proof.PoleUpd.pole_upd_walk : PoleUpd.dCheck sy ctx = true` と `Proof.PoleUpdCtl.pole_upd_rows` です。`Proof.PoleNear` は `pole_near_su` と `pole_upd_walk` から `nCheck` を証明します。

## 測ったもの

ROM の上で（ネイティブに）:

| 検査 | 結果 | 時間、メモリ |
|---|---|---|
| 歩きの探索（`pole-keep upd check`） | 失敗 0、キー 141,181 | 51 秒（負荷が大きいとき 95 秒） |
| `dCheck`（`pole-keep upd check`） | true | 60 秒（負荷が大きいとき 108 秒）。探索と検査で 4.3 GB。同じ実行で 42 回目の `hCheck` は 58 秒 |
| 行に 192 px の上限をおいた同じ歩き | 失敗 8、頭の行の保存で（大きさが 1 より大きい状態で、行 224 px と 240 px） | |
| すべての書き込みでも `okW` を求めた同じ歩き | 22 か所で失敗 3,102（上の表の書き込み） | 142 秒、2.0 GB |
| 切り替えの行での `invCheckK`（`pole-keep upd rows`） | true: 操作中の状態 4 つ、そこで保存されたバイトは 0 と分かる | 検査に 19 秒（負荷が大きいとき、行を作るのも含めて 35 秒） |
| 全体の `prove.py` での非公開の `Proof.PoleUpd` | ビルド成功 | 153 秒（マシンで `prove.py` が 3 つ。プログラムの探索と検査: 95 秒と 108 秒） |
| 全体の `prove.py` での非公開の `Proof.PoleUpdCtl` | ビルド成功 | 53 秒 |
| 非公開の `Proof.PoleNear`（`sCheck ∧ uCheck`、そのあと `nCheck`） | ビルド成功 | 178 秒（42 回目: 静かなマシンで 121 秒） |

行 224 px と 240 px は、バッファの最初の行の上に回りこむ 2 つの行です（高さと足す量の和が 32 px 未満）。歩きは、大きさのバイトが 1 より大きく、頭の上限を 2 つの項目のあとから読む状態で、頭の保存でこれに届きます。これらも `B` をはずれるので、不変条件はこれを許します。

`pole-keep parser FM2 96`（終了コード 0）:

| | TAS | ランダム 900–1089 | 最初の操作からのランダム |
|---|---|---|---|
| 地上で操作中に始まるフレーム | 608 | 14,318 | 25,980 |
| そのうち `InvU` のないもの | 0 | 0 | 0 |
| その始めでの保存された行（px） | 0、112 | 0、112 | 0、48、112 |
| そこでの保存された下位バイト | 1 つ目のバッファの列 0 と 10、2 つ目の列 7 | 1 つ目のバッファの列 0 と 10 | 1 つ目のバッファの列 0、2 つ目の列 0、4 から 8 |
| 保存されたバイトの書き込み | 4 | 8 | 22 |
| そのうち頭の 2 つの保存でないもの | 0 | 0 | 0 |
| 書き込むルーチンの書き込み | 2 | 12 | 11 |
| そのうち `BcR` が false のもの | 0 | 0 | 0 |
| そのうち `InvU` のないフレームのもの | 0 | 0 | 0 |
| 狭めた `bKeep` を求める書き込み（`ResidU`） | 0 | 0 | 0 |

指示の検査（`pole-frame-check`、`pole-rule-check`、`pole-read-check`、`pole-height-check`、`pole-far-check`、`pole-keep check`、`search`、`parser`、`ctl`、`coin`、`bcol`、`near-check`、`offset-check`、`stair-check`、`uncut-check`、`floor check`、`floor q0`、`floor r-once`、`castle pre`、`castle search`、`castle check`、`head check`、動画と 1089 フレームからの `route-check`）と、`upd check`、`upd rows` は、最後のバイナリで終了コード 0 で終わりました。`FrameKeep` のガードは変えていないので、`keep-frames-check` と `up-clean-u` は動かしていません。

## 証明していないこと

* `KeepU`: 頭の 2 つの保存のほかの、添字かポインタを通す書き込みは、保存されたバイトを書かない（上の走りでは一度もない）。これと操作の始めの `InvU`（`PoleUpdCtl.invU₀`）があれば、触るフレームのルーチン、モード、タスクの最初の書き込みまで、`bKeep` は書き込むルーチンの書き込みで何も求めません。
* `ResidU` のほかの場所での `bKeep`: `ErACM`、つた、`HandleEToBGCollision` の書き込み。`InvS` で始まらないフレームか、ルーチン、モード、タスクをアドレスで書く最初の書き込みのあとの、頭の 2 つの書き込みと書き込むルーチンの書き込み。機械が `InvU` をもたないところの、書き込むルーチンの書き込み。（48 回目のラウンドは `HandleEToBGCollision` の書き込みでの `bKeep` を狭めます: [敵の下の空のブロックはブロックのバッファの列をはずれる](f-6-17-31-PoleEToBG-ja.md)。）
* `stairRow`、`coinBuf`、`readC`、`bufAll`、`keepB`: 変わりません。

`ErACM` の書き込み（このラウンドの 2 つ目の目標）は試しましたが、証明していません。`ErACM` は、コインの検査が読んだマスを、最後のブロックのバッファのルーチンのポインタと行で消します。書き込み先が `B` なら、検査は `B` そのものをコインとして読んだことになりますが、`B` は 32 未満の列の番号です。2 つの歩きを試し、どちらも残していません:

| 試したもの | 結果 |
|---|---|
| 書き込み先が `B` かもしれないブロックのバッファの読み込みで（ポインタの下位バイトと `Y` の分からないビットが 6 以下）、ポインタと `Y` をその値に分け、書き込み先が `B` のところでは `B` を 32 未満と 32 以上に分ける。表は `B` を保つ。`ErACM` の書き込みでは `B` について `missT` か、状態の `B` が 32 以上 | 失敗 12、すべて `ErACM` の書き込みで（42 回目: 21）。キー 140,310、負荷ありで 509 秒。失敗した状態では、ポインタの下位バイトは 2 つ目のバッファの最初の行にあり、書き込みで行のバイト、`Y`、`B` が分からない。そこへの表の状態は、横の検査の補助のルーチン（当たり判定のルーチンのコードの外）を、高さと行が分からないまま通る |
| 同じもので、当たり判定のルーチンとそれが呼ぶルーチンの中ではキーが高さと行を保つ | `ErACM` の書き込みで失敗 32（そこではまだ行が分からない）、キー 248,919、390 秒、4.7 GB |

測った走りでは、`ErACM` の書き込みは地上で一度も動きません（上の表の 3 つの列で 0、0、0）。

44 回目: 歩きはポインタを通す書き込みと、ゼロページと添字を通す書き込みを調べます。なので、このページの主張では `KeepU` のかわりに `PoleUpd.KeepV`、`Run.invUAll` では `PoleUpd.KeepA`（絶対アドレスと添字を通す書き込みだけ）です。`KeepA` は証明していません（[保存された行と下位バイト](f-6-17-27-PoleSaved-ja.md)）。`ErACM` の書き込みには、触るフレームより前のフレームでは来ません（[触るフレームより前のフレームはコインを消す書き込みに来ない](f-6-17-28-PoleErase-ja.md)）。

45 回目（[保存されたバイトとブロックのバッファの列を、いっしょに追う](f-6-17-29-PoleUpdRun-ja.md)）: `InvU` と `PoleBcol` の歩きの事実を、フレームの命令についての 1 つの帰納法でいっしょに証明します（`PoleUpdRun.joint_frame`）。`PoleUpd.KeepA` は新しいフィールド `keepA` です。なので `bKeep` は、更新ルーチンの書き込みでは、`InvU` と `BInv` の両方では始まらないフレームでだけ求めます（`PoleUpdRun.AskedU`）。操作の始めで両方があれば、触るフレームまでにそのようなフレームはありません（`Run.askedUNone`）。`PoleUpd.notInv_of_residU` は新しいものです。

**ファイル。** `Theorems/PoleUpd.lean`、`Theorems/PoleUpdCtl.lean`（新しい）、`Theorems/PoleHead.lean`（`PoleNear.nCheck` を外に移した）、`Theorems/PoleJoin.lean`（`bKeep`、`Run.bNoW`、`Run.invUAll`）、`Main.lean`（`genPoleUpd`、`genPoleUpdCtl`、`genPoleNear`、`pole-keep upd`、解析の 43 回目のラウンドの数）。
